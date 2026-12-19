"""Fractional core occupation and relaxed charged final states for isolated atoms."""
import json

import numpy as np

from src.atom import solve, local_xc, hartree
from src.hydrogen import HARTREE_TO_EV

ATOMS = {'He': 2, 'O': 8, 'Ti': 22, 'Fe': 26, 'Cu': 29, 'Nb': 41, 'Pd': 46}


def frozen_ion_total(a):
    """Evaluate the same energy functional after removing 1s charge without reoptimizing."""
    if a.model == 'bare' or a.occupations['1s'] != 2:
        raise ValueError('expected a neutral multi-electron ground configuration')
    widths = np.diff(np.r_[0., a.r, a.rmax])
    gradients = np.diff(np.r_[0., a.u1s, 0.])
    kinetic = a.kinetic - .5*np.sum(gradients**2/widths)
    radial = 4*np.pi*a.r**2*a.density-a.u1s**2
    q = a.weights*radial
    eps = local_xc(radial/(4*np.pi*a.r**2), a.model)[0]
    return float(kinetic + q@(-a.Z/a.r + .5*hartree(a.r, q) + eps))


def state(a):
    q = 4*np.pi*a.weights*a.r**2*a.density
    return {'total_Eh': a.total_energy, 'eps_1s_Eh': a.eps_1s, 'converged': a.converged,
            'electrons': float(q.sum()), 'charge_error': float(abs(q.sum()-a.Z+a.core_hole)),
            'scf_residual_Eh': a.residual, 'net_charge': a.core_hole,
            'tail_error_abs_rV': float(abs(a.r[-1]*a.v[-1]+a.core_hole))}


def compare_states(z, model, n=2400):
    a, b, c = (solve(z, n=n, model=model, core_hole=h, tol=1.e-9) for h in (0., .5, 1.))
    frozen = frozen_ion_total(a)
    delta = c.total_energy-a.total_energy
    simpson = -(a.eps_1s+4*b.eps_1s+c.eps_1s)/6
    return {
        'ground': state(a), 'half_hole': state(b), 'full_hole': state(c),
        'initial_eV': -a.eps_1s*HARTREE_TO_EV,
        'transition_state_eV': -b.eps_1s*HARTREE_TO_EV,
        'delta_scf_eV': delta*HARTREE_TO_EV,
        'frozen_removal_eV': (frozen-a.total_energy)*HARTREE_TO_EV,
        'relaxation_lowering_eV': (frozen-c.total_energy)*HARTREE_TO_EV,
        'transition_minus_delta_eV': (-b.eps_1s-delta)*HARTREE_TO_EV,
        'simpson_minus_delta_eV': (simpson-delta)*HARTREE_TO_EV,
    }


def run():
    cases = {symbol: {method: compare_states(z, method) for method in ('x', 'lda')}
             for symbol, z in ATOMS.items()}
    rows = [row for pair in cases.values() for row in pair.values()]
    states = [row[key] for row in rows for key in ('ground', 'half_hole', 'full_hole')]
    metrics = {
        'max_scf_residual_Eh': max(s['scf_residual_Eh'] for s in states),
        'max_charge_error': max(s['charge_error'] for s in states),
        'max_tail_error_abs_rV': max(s['tail_error_abs_rV'] for s in states),
        'min_relaxation_lowering_eV': min(r['relaxation_lowering_eV'] for r in rows),
        'max_transition_minus_delta_abs_eV': max(abs(r['transition_minus_delta_eV']) for r in rows),
        'max_simpson_minus_delta_abs_eV': max(abs(r['simpson_minus_delta_eV']) for r in rows),
    }
    checks = {
        'converged': all(s['converged'] for s in states) and metrics['max_scf_residual_Eh'] < 1.e-9,
        'occupations': metrics['max_charge_error'] < 1.e-10,
        'charge_tail': metrics['max_tail_error_abs_rV'] < 1.e-4,
        'relaxation_variational_control': metrics['min_relaxation_lowering_eV'] >= -1.e-6,
        'occupation_integral_consistency': metrics['max_simpson_minus_delta_abs_eV'] < .02,
    }
    return {
        'schema': 'xas-atomic-hole/1', 'eligible_for_material_ranking': False,
        'scope': 'isolated spherical atom, charged final state, fixed spectator occupations',
        'limitations': 'No promoted electron, solid-state screening, spin splitting or relativity. '
                       'Not an absolute XAS threshold.',
        'grid': {'n': 2400, 'rmax_bohr': 40., 'beta': 8.},
        'hartree_eV': HARTREE_TO_EV, 'source': 'CODATA 2022',
        'cases': cases, 'metrics': metrics, 'checks': checks, 'passed': all(checks.values())}


if __name__ == '__main__':
    result = run()
    print(json.dumps(result, allow_nan=False, indent=2))
    raise SystemExit(0 if result['passed'] else 1)
