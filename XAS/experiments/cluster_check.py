"""Recompute finite-cluster tensor checks with repository coordinates. NumPy only."""
import json
from pathlib import Path

import numpy as np

from src.cluster import (build_operator, dense_tensor, embedded_tensor, loss_tensor,
                         projected_loss, read_cluster)


ROOT = Path(__file__).resolve().parents[2]
FILES = {'FeO': 'a2e3a44b366e0c36e9be49727e500cdef0c4e517abff9daa7f516d1d8a5d6798',
         'Pd': '62f1c807b494fa3ec2d6af809ef062e2b4826c05f0535edd333a0ca5bf946ee5'}
ENERGIES = np.linspace(-1., 1., 17)+.05j
ROT = np.array([[-2., -2., 1.], [2., -1., 2.], [-1., 2., 2.]])/3.
AXIS = np.array([1., 2., 3.])/np.sqrt(14.)
POL = np.array([1., 1.j, 0.])/np.sqrt(2.)


def max_abs(a):
    return float(np.max(np.abs(a)))


def check_shape(g, strain):
    # Keep site membership and shell indices fixed under all geometric transforms.
    x = g.xyz @ (np.eye(3) + strain*np.outer(AXIS, AXIS))
    h = build_operator(x)
    src = g.absorber
    ref = dense_tensor(h, src, ENERGIES)
    rotated = build_operator(x@ROT.T + [1., -2., .25])
    order = np.arange(len(x))[::-1]
    permuted = build_operator(x[order])
    new_src = int(np.flatnonzero(order == src)[0])
    isotropic = np.trace(ref, axis1=1, axis2=2)[:, None, None]*np.eye(3)/3.
    field = h.reshape(len(x), 4, len(x), 4)
    field = field[np.arange(len(x)), :, np.arange(len(x)), :][:, 1:, 1:]
    depth_results = []
    for depth in (0, 1, 2):
        inside = np.flatnonzero(g.shell <= depth)
        exact = embedded_tensor(h, src, inside, ENERGIES)
        rotated_exact = embedded_tensor(rotated, src, inside, ENERGIES)
        reordered = embedded_tensor(permuted, new_src, np.flatnonzero(g.shell[order] <= depth),
                                    ENERGIES)
        diagonal = embedded_tensor(h, src, inside, ENERGIES, diagonal_only=True)
        rotated_diagonal = embedded_tensor(rotated, src, inside, ENERGIES, diagonal_only=True)
        cropped = embedded_tensor(h, src, inside, ENERGIES, omit_outer=True)
        depth_results.append({
            'shell_depth': depth, 'inner_sites': len(inside), 'outer_sites': len(x)-len(inside),
            'embedding_vs_dense_max_abs': max_abs(exact-ref),
            'rotation_translation_max_abs': max_abs(rotated_exact-ROT@ref@ROT.T),
            'polarization_max_abs': max_abs(projected_loss(rotated_exact, ROT@POL)
                                             -projected_loss(ref, POL)),
            'site_reordering_max_abs': max_abs(reordered-ref),
            'diagonal_sigma_vs_dense_max_abs': max_abs(diagonal-ref),
            'diagonal_sigma_rotation_defect': max_abs(rotated_diagonal-ROT@diagonal@ROT.T),
            'omitted_sigma_vs_dense_max_abs': max_abs(cropped-ref),
        })
    return {
        'axial_extension': strain,
        'center_field_frobenius': float(np.linalg.norm(field[src])),
        'max_abs_onsite_trace': max_abs(np.trace(field, axis1=1, axis2=2)),
        'anisotropy_max_abs': max_abs(ref-isotropic),
        'reciprocity_max_abs': max_abs(ref-ref.transpose(0, 2, 1)),
        'min_loss_eigenvalue': float(np.linalg.eigvalsh(loss_tensor(ref)).min()),
        'boundaries': depth_results,
    }


def run():
    cases = {}
    for name, expected in FILES.items():
        path = ROOT/'calculation/engine/inputs'/name/'base.inp'
        g = read_cluster(path)
        if g.source_hash != expected:
            raise ValueError(f'changed geometry input for {name}')
        cases[name] = {
            'source': path.relative_to(ROOT).as_posix(), 'sha256': g.source_hash,
            'source_sites': g.source_count, 'central_element': g.labels[g.absorber],
            'shell_populations': np.bincount(g.shell).tolist(), 'operator_dimension': 4*len(g.xyz),
            'original': check_shape(g, 0.), 'synthetic_strain': check_shape(g, 1./8.),
        }
    cubic = [c['original'] for c in cases.values()]
    strained = [c['synthetic_strain'] for c in cases.values()]
    geometries = cubic+strained
    rows = [r for geom in geometries for r in geom['boundaries']]
    errors = {k: max(r[k] for r in rows) for k in (
        'embedding_vs_dense_max_abs', 'rotation_translation_max_abs',
        'site_reordering_max_abs', 'polarization_max_abs')}
    errors.update({
        'max_abs_onsite_trace': max(g['max_abs_onsite_trace'] for g in geometries),
        'reciprocity_max_abs': max(g['reciprocity_max_abs'] for g in geometries),
        'cubic_anisotropy': max(g['anisotropy_max_abs'] for g in cubic),
        'cubic_center_only_diagonal_sigma_false_pass': max(
            g['boundaries'][0]['diagonal_sigma_vs_dense_max_abs'] for g in cubic),
    })
    controls = {
        'min_loss_eigenvalue': min(g['min_loss_eigenvalue'] for g in geometries),
        'min_strained_center_field': min(g['center_field_frobenius'] for g in strained),
        'min_strained_anisotropy': min(g['anisotropy_max_abs'] for g in strained),
        'min_omitted_sigma_defect': min(r['omitted_sigma_vs_dense_max_abs'] for r in rows),
        'min_diagonal_sigma_after_including_first_shell': min(
            g['boundaries'][1]['diagonal_sigma_vs_dense_max_abs'] for g in cubic),
        'min_strained_diagonal_sigma_defect': min(
            r['diagonal_sigma_vs_dense_max_abs'] for g in strained for r in g['boundaries']),
        'min_strained_diagonal_rotation_defect': min(
            r['diagonal_sigma_rotation_defect'] for g in strained for r in g['boundaries']),
    }
    max_error, min_signal = 1.e-10, 1.e-3
    checks = {k: v <= max_error for k, v in errors.items()}
    checks.update({k: v >= min_signal for k, v in controls.items()})
    return {
        'schema': 'xas-cluster-tensor/1', 'eligible_for_material_ranking': False,
        'scope': 'fixed geometry only, dimensionless finite scalar-vector Coulomb operator',
        'reference': 'dense solution on the same three-shell cluster for three dipole columns',
        'candidate': 'spectral elimination of all exterior degrees of freedom inside that cluster',
        'real_energy_grid': ENERGIES.real.tolist(), 'imaginary_shift': float(ENERGIES.imag[0]),
        'coordinates': 'angstrom', 'strain_axis': AXIS.tolist(), 'rotation': ROT.tolist(),
        'translation': [1., -2., .25], 'polarization': '(1,i,0)/sqrt(2)',
        'cases': cases, 'metrics': {**errors, **controls},
        'limits': {'max_error': max_error, 'min_control_signal': min_signal},
        'checks': checks, 'passed': all(checks.values()),
    }


if __name__ == '__main__':
    result = run()
    print(json.dumps(result, allow_nan=False, indent=2))
    raise SystemExit(0 if result['passed'] else 1)
