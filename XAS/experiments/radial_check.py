"""Validate the projected Coulomb resolvent. Optional timings are local, never a score."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import sys
import time

THREADS = ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS',
           'MKL_NUM_THREADS', 'BLIS_NUM_THREADS')
if __name__ == '__main__':
    for name in THREADS:
        os.environ[name] = '1'  # before loading BLAS

import numpy as np

from src.hydrogen import finite_box_solution
from src.projected_radial import radial_kernel

GRIDS = (199, 399, 799)
RADIUS = 60.
ETA = .003
OMEGA = np.linspace(.3, .9, 241) + 1j*ETA
PROBLEM = {'charge': 1., 'radius_a0': RADIUS, 'interior_points': list(GRIDS),
           'omega_Eh': {'start': .3, 'end': .9, 'count': len(OMEGA), 'eta': ETA}}


def dense(n):
    """Two complete Hermitian eigensolves and complex pole expansion on the same grid."""
    b = finite_box_solution(rmax=RADIUS, n_points=n)
    g = np.sum(b.dipoles_z**2 / (OMEGA[:, None] - (b.p_energies - b.ground_energy)), axis=1)
    return b.ground_energy, b.p2_energy, b.line_strength, b.trk_sum, g


def native(kernel, name, n):
    x = kernel.solve(OMEGA, n_points=n, rmax=RADIUS, backend=name)
    return x.ground_energy, x.p2_energy, x.line_strength, x.trk_sum, x.response


def errors(ref, test):
    delta = np.abs(ref[-1] - test[-1])
    return {'pole_energy_max_abs_Eh': max(abs(test[i]-ref[i]) for i in (0, 1)),
            'strength_abs': abs(test[2]-ref[2]),
            'trk_abs': abs(test[3]-ref[3]),
            'response_peak_normalized_max': float(delta.max()/np.abs(ref[-1]).max()),
            'response_relative_l2': float(np.linalg.norm(delta)/np.linalg.norm(ref[-1]))}


LIMITS = {'pole_energy_max_abs_Eh': 1.e-10, 'strength_abs': 1.e-10, 'trk_abs': 1.e-10,
          'response_peak_normalized_max': 1.e-9, 'response_relative_l2': 1.e-9,
          'eigen_residual_Eh': 1.e-10, 'eigenvector_norm_error': 1.e-12,
          'trk_identity_error': 1.e-10, 'narrow_pole_strength_error': 1.e-9}


def report(kernel):
    rows = []
    for n in GRIDS:
        ref = dense(n)
        x = kernel.solve(OMEGA, n_points=n, rmax=RADIUS)
        gap = x.p2_energy - x.ground_energy
        eta = 1.e-6
        pole = kernel.solve([gap + 1j*eta], n_points=n, rmax=RADIUS).response[0]
        row = {'n': n, 'ground_energy_Eh': x.ground_energy, 'p2_energy_Eh': x.p2_energy,
               'strength': x.line_strength, 'trk': x.trk_sum,
               'min_minus_imag_G': float(-x.response.imag.max()),
               **errors(ref, (x.ground_energy, x.p2_energy, x.line_strength, x.trk_sum, x.response)),
               'eigen_residual_Eh': x.eigen_residual, 'eigenvector_norm_error': x.norm_error,
               'trk_identity_error': x.trk_residual,
               'narrow_pole_strength_error': float(abs(-2*gap*eta*pole.imag - x.line_strength))}
        rows.append(row)
    metrics = {key: max(r[key] for r in rows) for key in LIMITS}
    checks = {k: metrics[k] <= bound for k, bound in LIMITS.items()}
    checks['positive_loss'] = all(r['min_minus_imag_G'] > 0. for r in rows)
    return {'schema': 'xas-projected-radial/1', 'abi': 'xas_radial_v1',
            'problem': PROBLEM, 'response_units': 'a0^2/Eh',
            'scope': 'finite Dirichlet box, unsoftened Coulomb potential, positive-energy pseudostates',
            'reference': 'two dense NumPy eigh calls and all p poles',
            'candidate': 'lowest s and p by bisection and inverse iteration, projected Schur recursion',
            'pole_eta_Eh': 1.e-6, 'eligible_for_material_ranking': False,
            'rows': rows, 'metrics': metrics, 'limits': LIMITS, 'checks': checks,
            'passed': all(checks.values())}


def run():
    with radial_kernel() as kernel:
        return report(kernel)


def rotation(names, index):
    r = index % len(names)
    return names[r:]+names[:r]


def timed(kernel, n, name):
    start = time.perf_counter_ns()
    result = dense(n) if name == 'dense_eigh' else native(kernel, name, n)
    return time.perf_counter_ns()-start, result


def bench(kernel, build_ns):
    if any(os.environ.get(k) != '1' for k in THREADS):
        raise RuntimeError('run the timing CLI in a clean process with one-thread BLAS limits')
    names = ('dense_eigh', *kernel.backends)
    rows = []
    repeats = 3*len(names)
    for i, n in enumerate(GRIDS):
        order = rotation(names, i)
        initial = {name: timed(kernel, n, name) for name in order}
        reference = initial['dense_eigh'][1]
        accuracy = {k: errors(reference, initial[k][1]) for k in kernel.backends}
        if any(v > LIMITS[key] for vals in accuracy.values() for key, v in vals.items()):
            raise RuntimeError('inaccurate timing control')
        warmup = {name: timed(kernel, n, name)[0] for name in reversed(order)}
        samples = {k: [] for k in names}
        for trial in range(repeats):
            for name in rotation(order, trial):
                elapsed, value = timed(kernel, n, name)
                samples[name].append(elapsed)
                # Keep correctness outside the measured interval. Reconstructed every time.
                if any(v > LIMITS[key] for key, v in errors(reference, value).items()):
                    raise RuntimeError('timed calculation changed its result')
        med = {k: statistics.median(v) for k, v in samples.items()}
        ratio = {k: med[k]/med['projected'] for k in names if k != 'projected'}
        rows.append({'n': n, 'order_first': list(order), 'errors_vs_dense': accuracy,
                     'first_call_ns': {k: initial[k][0] for k in names}, 'warmup_ns': warmup,
                     'raw_ns': samples, 'median_ns': med, 'ratio_to_projected': ratio,
                     'reached_100x_against': {k: x >= 100. for k, x in ratio.items()}})
    config = getattr(np.__config__, 'CONFIG', {}).get('Build Dependencies', {})
    return {'schema': 'xas-radial-local-timing/1', 'problem': PROBLEM,
            'eligible_for_material_ranking': False, 'independent_reproduction': False,
            'scope': 'Hamiltonian construction, eigenpairs, f, TRK and complex 241-point response; '
                     'including Python dispatch and allocations. No persistent state or factor cache.',
            'exclusions': 'interpreter startup, imports, compilation, input grid, validation, reporting',
            'unit': 'ns', 'clock': 'perf_counter_ns', 'build_and_load_ns': build_ns,
            'first_call': 'first per size and method in the same process, not filesystem-cold',
            'protocol': 'first, one warmup in reverse order, then rotate starting method each round',
            'warm_rounds': repeats, 'cpu_architecture': platform.machine(),
            'system': platform.system(), 'release': platform.release(),
            'cpu': (subprocess.check_output(['sysctl', '-n', 'machdep.cpu.brand_string'], text=True).strip()
                    if sys.platform == 'darwin' else platform.processor()),
            'python': platform.python_version(), 'numpy': np.__version__,
            'numpy_blas': config.get('blas', {}).get('name', 'unknown'),
            'thread_environment': {k: os.environ[k] for k in THREADS},
            'compiler': subprocess.check_output(['c++', '--version'], text=True).splitlines()[0],
            'flags': kernel.flags, 'rows': rows}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, help='precision JSON (defaults to stdout)')
    parser.add_argument('--timings', type=Path, help='separate local timing file, never used for CI')
    args = parser.parse_args()
    if args.timings and args.output and args.timings.resolve() == args.output.resolve():
        parser.error('use distinct files for accuracy and local timings')
    before = time.perf_counter_ns()
    with radial_kernel() as lib:
        elapsed = time.perf_counter_ns()-before
        timing = bench(lib, elapsed) if args.timings else None
        result = report(lib)
    rendered = json.dumps(result, allow_nan=False, indent=2)+'\n'
    if args.output:
        args.output.write_text(rendered)
    else:
        print(rendered, end='')
    if result['passed'] and args.timings:
        args.timings.write_text(json.dumps(timing, allow_nan=False, indent=2)+'\n')
    raise SystemExit(0 if result['passed'] else 1)
