"""Independent neutral-atom checks using an analytic Coulomb limit and NIST SRD 141."""
import json

import numpy as np

from src.atom import solve, local_xc

# Reference values in Hartree, nonrelativistic neutral LDA only. Never passed to solve.
NIST = {
    'H': (1, -.445671, -.233471, 0),
    'He': (2, -2.834836, -.570425, 1),
    'O': (8, -74.473077, -18.758245, 6),
    'Ti': (22, -847.277216, -177.276643, 21),
    'Fe': (26, -1261.093056, -254.225505, 25),
    'Cu': (29, -1637.785861, -320.788520, 28),
    'Nb': (41, -3751.196175, -673.762530, 39),
    'Pd': (46, -4935.368406, -860.134909, 44),
}
BASE = 'https://www.nist.gov/pml/atomic-reference-data-electronic-structure-calculations/'
GRIDS = (1200, 2400, 4800)
TOL = 1.e-9


def diagnostics(a):
    """Reconstruct norms, Poisson charge, discrete eigen-equations and virial."""
    q = 4*np.pi*a.r**2*a.density*a.weights
    perp = 0.
    eigen = 0.
    widths = np.diff(np.r_[0., a.r, a.rmax])
    for name, u in a.orbitals.items():
        for other, y in a.orbitals.items():
            if name[-1] == other[-1]:
                perp = max(perp, abs(np.dot(a.weights*u, y) - (name == other)))
        ell = 'spd'.index(name[-1])
        eps = a.eigenvalues[name]
        lap = np.diff(np.diff(np.r_[0., u, 0.])/widths)/a.weights
        error = -.5*lap+(a.v + ell*(ell+1)/(2*a.r**2)-eps)*u
        eigen = max(eigen, np.linalg.norm(np.sqrt(a.weights)*error)/max(abs(eps), 1.))
    vxc = local_xc(a.density, a.model)[1]
    virial = 2*a.kinetic+a.nuclear+a.coulomb+3*(q@vxc-a.xc)
    weighted_eigen = sum(a.occupations[k]*e for k, e in a.eigenvalues.items())
    total_from_eigen = weighted_eigen-a.coulomb+a.xc-q@vxc
    return {
        'charge_error': float(abs(q.sum()-sum(a.occupations.values()))),
        'radial_orthogonality_error': float(perp),
        'eigen_equation_relative_residual': float(eigen),
        'virial_relative_error': float(abs(virial/a.total_energy)),
        'eigenvalue_sum_error_Eh': float(abs(total_from_eigen-a.total_energy)),
        'scf_residual_Eh': a.residual,
    }


def bare_checks():
    rows = {}
    for z in (1, 26, 41):
        a = solve(z, model='bare')
        exact = 2*z**1.5*a.r*np.exp(-z*a.r)
        # A dilated 1s trial tested in exactly the same weak form as the solver.
        trial = a.r*np.exp(-.8*z*a.r)
        gradients = np.diff(np.r_[0., trial, 0.])
        widths = np.diff(np.r_[0., a.r, a.rmax])
        energy = (.5*np.sum(gradients**2/widths)+(a.v*trial**2)@a.weights)/(a.weights@trial**2)
        rows[str(z)] = {
            'electrons': 1, 'total_Eh': a.total_energy,
            'relative_energy_error': abs(a.total_energy/(-.5*z*z)-1.),
            'one_s_L2_error': float(np.sqrt(a.weights@(a.u1s-exact)**2)),
            'trial_above_discrete_minimum_Eh': float(energy-a.total_energy),
        }
    return rows


def neutral_case(symbol):
    z, et, eps, page = NIST[symbol]
    states = [solve(z, model='lda', n=n, tol=TOL) for n in GRIDS]
    a = states[1]
    # Extend the outer wall while retaining every point of the original mesh.
    beta = 8.*2521/2401
    radius = 40.*np.expm1(beta)/np.expm1(8.)
    extended = solve(z, model='lda', n=2520, beta=beta, rmax=radius, tol=TOL)
    if not np.allclose(extended.r[:2400], a.r, atol=1.e-12, rtol=0.):
        raise ValueError('wall test changed the original grid')
    re = np.array([et, eps])
    values = np.array([[b.total_energy, b.eps_1s] for b in states])
    factor = ((GRIDS[2]+1)/(GRIDS[1]+1))**2
    extrap = (factor*values[2]-values[1])/(factor-1.)
    # The total-energy order is robust even for H and He on fine grids.
    order = np.log2(abs((values[0, 0]-values[1, 0])/(values[1, 0]-values[2, 0])))
    grid = [{'n': n, 'total_Eh': b.total_energy, 'eps_1s_Eh': b.eps_1s,
             'converged': b.converged} for n, b in zip(GRIDS, states, strict=True)]
    return {
        'Z': z, 'occupations': a.occupations, 'grid': grid,
        'nist': {'source': BASE+'atomic-reference-data-electronic-7-'+str(page),
                 'total_Eh': et, 'eps_1s_Eh': eps},
        'box_test': {'converged': extended.converged, 'rmax_bohr': float(radius),
                     'max_energy_change_Eh': max(abs(a.total_energy-extended.total_energy),
                                                abs(a.eps_1s-extended.eps_1s))},
        'total_energy_order': float(order),
        'extrapolated': {'total_Eh': float(extrap[0]), 'eps_1s_Eh': float(extrap[1]),
                         'total_abs_error_Eh': float(abs(extrap[0]-re[0])),
                         'eps_1s_abs_error_Eh': float(abs(extrap[1]-re[1]))},
        'default_grid': {'highest_occupied_Eh': max(a.eigenvalues.values()),
                         'density_nonnegative': bool(np.all(a.density >= 0)),
                         'screened_tail_abs_rV': float(abs(a.r[-1]*a.v[-1])),
                         **diagnostics(a)},
    }


def run():
    cases = {symbol: neutral_case(symbol) for symbol in NIST}
    bare = bare_checks()
    exchange = solve(1, model='x', tol=TOL)
    interrupted = solve(26, model='lda', n=480, maxiter=1)
    limits = {
        'charge_error': 1.e-10, 'radial_orthogonality_error': 1.e-11,
        'eigen_equation_relative_residual': 1.e-7, 'virial_relative_error': 1.e-6,
        'eigenvalue_sum_error_Eh': 1.e-7, 'scf_residual_Eh': TOL, 'screened_tail_abs_rV': 1.e-4,
    }
    metrics = {key: max(c['default_grid'][key] for c in cases.values()) for key in limits}
    metrics.update({
        'max_bare_relative_energy_error': max(c['relative_energy_error'] for c in bare.values()),
        'max_bare_one_s_L2_error': max(c['one_s_L2_error'] for c in bare.values()),
        'max_box_energy_change_Eh': max(c['box_test']['max_energy_change_Eh'] for c in cases.values()),
        'max_extrapolated_total_abs_error_Eh': max(c['extrapolated']['total_abs_error_Eh']
                                                   for c in cases.values()),
        'max_extrapolated_eps_1s_abs_error_Eh': max(c['extrapolated']['eps_1s_abs_error_Eh']
                                                    for c in cases.values()),
        'max_order_deviation_from_two': max(abs(c['total_energy_order']-2.) for c in cases.values()),
    })
    limits.update({'max_bare_relative_energy_error': 1.e-5, 'max_bare_one_s_L2_error': 1.e-5,
                   'max_box_energy_change_Eh': 1.e-8, 'max_extrapolated_total_abs_error_Eh': 1.e-6,
                   'max_extrapolated_eps_1s_abs_error_Eh': 1.e-6,
                   'max_order_deviation_from_two': .05})
    checks = {k: v <= limits[k] for k, v in metrics.items()}
    checks.update({
        'converged': all(c['box_test']['converged'] and all(s['converged'] for s in c['grid'])
                         for c in cases.values()) and exchange.converged,
        'density_nonnegative': all(c['default_grid']['density_nonnegative'] for c in cases.values()),
        'occupied_orbitals_bound': all(c['default_grid']['highest_occupied_Eh'] < 0.
                                       for c in cases.values()),
        'discrete_variational_control': all(r['trial_above_discrete_minimum_Eh'] > 0.
                                            for r in bare.values()),
        'interrupted_scf_flagged': not interrupted.converged,
        'one_electron_self_interaction_visible': exchange.total_energy > -.49
            and cases['H']['grid'][1]['total_Eh'] > -.49,
    })
    return {
        'schema': 'xas-spherical-atom/1', 'eligible_for_material_ranking': False,
        'scope': 'isolated fixed-occupation nonrelativistic atoms, not experimental K edges',
        'model': 'unpolarized Dirac exchange and VWN V correlation',
        'reference': 'NIST SRD 141 neutral LDA, https://doi.org/10.18434/T4ZP4F',
        'grid': {'n': list(GRIDS), 'rmax_bohr': 40., 'beta': 8., 'default_n': 2400},
        'cases': cases, 'one_electron_bare': bare,
        'self_interaction_control': {'H_exchange_only_total_Eh': exchange.total_energy,
                                     'H_exchange_only_eps_1s_Eh': exchange.eps_1s},
        'interrupted_scf': {'Z': interrupted.Z, 'iterations': interrupted.iterations,
                            'converged': interrupted.converged, 'residual_Eh': interrupted.residual},
        'metrics': metrics, 'limits': limits, 'checks': checks, 'passed': all(checks.values())}


if __name__ == '__main__':
    result = run()
    print(json.dumps(result, allow_nan=False, indent=2))
    raise SystemExit(0 if result['passed'] else 1)
