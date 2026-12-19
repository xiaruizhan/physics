"""SRD 141 neutral RLDA checks and charged 1s-removal calculations, offline."""
import json

from src.rel_atom import NIST_C, point_orbital, solve
from src.hydrogen import HARTREE_TO_EV as EV
from src import atom

# SRD 141 neutral atoms, RLDA column (not scalar-relativistic), Hartree units.
# These data are used only for external checks, not in the eigensolver.
NIST = {
    'H': (1, 0, -.445668, -.233463),
    'He': (2, 1, -2.834785, -.570345),
    'O': (8, 6, -74.508653, -18.758088),
    'Ti': (22, 21, -851.162463, -178.025322),
    'Fe': (26, 25, -1269.229080, -255.897914),
    'Cu': (29, 28, -1650.910397, -323.589541),
    'Nb': (41, 39, -3811.664288, -687.191097),
    'Pd': (46, 44, -5035.797726, -882.650191),
}
NB_TERMS = {'kinetic': 3935.847422, 'nuclear': -9205.483401, 'coulomb': 1568.219778,
            'xc': -110.248086, 'eps_2p1/2': -88.453826, 'eps_2p3/2': -84.962401}
BASE = 'https://www.nist.gov/pml/atomic-reference-data-electronic-structure-calculations/'
GRIDS = (1200, 2400, 4800)
TOL = 1.e-10


def extract(a):
    row = {'eps_1s': a.eps_1s, 'total': a.total_energy}
    if a.Z == 41:
        row.update({'eps_2p1/2': a.eigenvalues['2p1/2'], 'eps_2p3/2': a.eigenvalues['2p3/2'],
                    **{k: getattr(a, k) for k in ('kinetic', 'nuclear', 'coulomb', 'xc')}})
    return row


def diagnostics(a):
    norm = max(abs(a.large[k]**2@a.weights+a.small[k]**2@a.mid_weights-1.)
               for k in a.eigenvalues)
    return {
        'hole': a.core_hole, 'converged': a.converged,
        'min_occupied_Eh': min(a.eigenvalues.values()),
        'max_occupied_Eh': max(a.eigenvalues.values()),
        'charge_error': float(abs(a.charges.sum()-(a.Z-a.core_hole))),
        'norm_error': float(norm), 'orthogonality_error': a.orthogonality_error,
        'scaled_residual_Eh': a.residual, 'unscaled_residual_Eh': a.raw_residual,
        'small_component_electrons': a.small_component_electrons,
        'total_Eh': a.total_energy, 'eps_1s_Eh': a.eps_1s,
    }


def observables(a, half=None, full=None):
    result = {'initial_eV': -a.eps_1s*EV}
    if half is not None:
        result.update({
            'transition_state_eV': -half.eps_1s*EV,
            'delta_scf_eV': (full.total_energy-a.total_energy)*EV,
            'simpson_eV': -(a.eps_1s+4*half.eps_1s+full.eps_1s)*EV/6,
        })
    return result


def extrapolate(lower, upper):
    return {k: (4*upper[k]-x)/3 for k, x in lower.items()}


def atom_case(symbol, *, grids=GRIDS, **kwargs):
    z, page, et, core = NIST[symbol]
    reference = {'total': et, 'eps_1s': core}
    if symbol == 'Nb':
        reference.update(NB_TERMS)
    rows = []
    for n in grids:
        holes = (0., .5, 1.) if z > 1 else (0.,)
        states = [solve(z, intervals=n, core_hole=h, tol=TOL, **kwargs) for h in holes]
        rows.append({'intervals': n, 'neutral_Eh': extract(states[0]),
                     'states': [diagnostics(a) for a in states],
                     'observables': observables(*states)})
    neutral = extrapolate(rows[-2]['neutral_Eh'], rows[-1]['neutral_Eh'])
    extrap = extrapolate(rows[-2]['observables'], rows[-1]['observables'])
    return {'Z': z, 'occupation': states[0].occupations,
            'nist_url': BASE+'atomic-reference-data-electronic-7-'+str(page),
            'nist_RLDA_Eh': reference, 'grid': rows,
            'neutral_extrapolated_Eh': neutral,
            'nist_error_Eh': {k: neutral[k]-x for k, x in reference.items()},
            'extrapolated': extrap}


def point_check():
    z = 41
    rows = {}
    for name, n, kappa in (('1s1/2', 1, -1), ('2p1/2', 2, 1), ('2p3/2', 2, -2)):
        gamma = (kappa**2-(z/NIST_C)**2)**.5
        exact = NIST_C**2*((1+(z/NIST_C/(n-abs(kappa)+gamma))**2)**(-.5)-1.)
        measured = [point_orbital(z, n, kappa, intervals=count) for count in GRIDS]
        best = (4*measured[-1]-measured[-2])/3
        rows[name] = {'analytic_Eh': exact, 'numerical_Eh': measured,
                      'extrapolated_Eh': best, 'abs_error_Eh': abs(best-exact)}
    return rows


def nonrelativistic_nb():
    rows = []
    valid = True
    for n in (2400, 4800):
        states = [atom.solve(41, model='lda', core_hole=h, n=n, tol=1.e-9)
                  for h in (0., .5, 1.)]
        valid &= all(a.converged for a in states)
        rows.append(observables(*states))
    ratio = (4801/2401)**2
    return {'grid': rows, 'interior_points': [2400, 4800], 'converged': valid,
            'extrapolated': {k: (ratio*rows[1][k]-x)/(ratio-1.) for k, x in rows[0].items()}}


def run():
    cases = {key: atom_case(key) for key in NIST}
    nb = cases['Nb']
    check = point_check()
    other = atom_case('Nb', grids=(2400, 4800), rmin=1.e-10, rmax=68.)
    alternate = atom_case('Nb', grids=(2400, 4800), occupation='lower_j')
    nr = nonrelativistic_nb()
    interrupted = solve(41, maxiter=1, intervals=1200)
    states = [a for case in (*cases.values(), other, alternate) for row in case['grid']
              for a in row['states']]
    previous = extrapolate(*(row['observables'] for row in nb['grid'][:2]))
    domain = {k: abs(x-other['extrapolated'][k]) for k, x in nb['extrapolated'].items()}
    metrics = {
        'max_norm_error': max(a['norm_error'] for a in states),
        'max_charge_error': max(a['charge_error'] for a in states),
        'max_orthogonality_error': max(a['orthogonality_error'] for a in states),
        'max_scaled_scf_residual_Eh': max(a['scaled_residual_Eh'] for a in states),
        'max_raw_scf_residual_Eh': max(a['unscaled_residual_Eh'] for a in states),
        'max_point_abs_error_Eh': max(r['abs_error_Eh'] for r in check.values()),
        'max_nist_1s_abs_error_Eh': max(abs(row['nist_error_Eh']['eps_1s']) for row in cases.values()),
        'max_nist_total_abs_error_Eh': max(abs(row['nist_error_Eh']['total']) for row in cases.values()),
        'max_domain_change_eV': max(domain.values()),
        'max_simpson_minus_delta_abs_eV': max(abs(c['extrapolated']['simpson_eV']-
                                                  c['extrapolated']['delta_scf_eV'])
                                             for c in cases.values() if c['Z'] > 1),
    }
    limits = {
        'max_norm_error': 1.e-8, 'max_charge_error': 1.e-8, 'max_orthogonality_error': 1.e-7,
        'max_scaled_scf_residual_Eh': 1.e-6, 'max_raw_scf_residual_Eh': 1.e-6,
        'max_point_abs_error_Eh': 1.e-4, 'max_nist_1s_abs_error_Eh': 1.e-3,
        'max_nist_total_abs_error_Eh': 1.e-2, 'max_domain_change_eV': .05,
        'max_simpson_minus_delta_abs_eV': .1,
    }
    checks = {key: metrics[key] < value for key, value in limits.items()}
    checks.update({
        'scf_converged': all(a['converged'] for a in states) and nr['converged'],
        'electron_branch': all(-NIST_C**2 < a['min_occupied_Eh'] <= a['max_occupied_Eh'] < 0.
                               for a in states),
        'interrupted_scf_flagged': not interrupted.converged,
        'nonzero_small_components': all(a['small_component_electrons'] > 0. for a in states),
    })
    return {
        'schema': 'xas-relativistic-atom/1', 'eligible_for_material_ranking': False,
        'scope': 'isolated point nuclei, spherical spin-averaged RLDA, charged 1s-hole state',
        'limitations': 'Not a neutral solid absorption threshold. No empirical shift.',
        'reference': 'NIST SRD 141 neutral RLDA, https://doi.org/10.18434/T4ZP4F',
        'c_au': NIST_C, 'hartree_eV_CODATA_2022': EV,
        'grid': {'rmin_bohr': 1.e-9, 'rmax_bohr': 48., 'log_intervals': list(GRIDS)},
        'cases': cases, 'Nb_point_Coulomb': check, 'Nb_nonrelativistic': nr,
        'Nb_relativistic_minus_nonrelativistic_eV': {
            k: x-nr['extrapolated'][k] for k, x in nb['extrapolated'].items()},
        'Nb_domain_control': {'rmin_bohr': 1.e-10, 'rmax_bohr': 68.,
                              'absolute_change_eV': domain, 'runs': other['grid']},
        'Nb_successive_extrapolation_shift_eV': {
            k: x-previous[k] for k, x in nb['extrapolated'].items()},
        'Nb_lower_j_first_control': alternate,
        'interrupted': {'Z': 41, 'iterations': interrupted.iterations,
                        'converged': interrupted.converged, 'residual_Eh': interrupted.residual},
        'metrics': metrics, 'limits': limits, 'checks': checks, 'passed': all(checks.values()),
    }


if __name__ == '__main__':
    result = run()
    print(json.dumps(result, allow_nan=False, indent=2))
    raise SystemExit(0 if result['passed'] else 1)
