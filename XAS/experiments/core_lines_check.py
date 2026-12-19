"""Numerical tests and public external comparisons for isolated K and L holes."""
from copy import deepcopy
import json
import math

from src import core_lines as lines, rel_atom as ra, promotion
from src.hydrogen import HARTREE_TO_EV as EV


GRIDS = (1200, 2400, 4800)
PATH = (.25, .5, .75)
TERMS = ('kinetic', 'nuclear', 'coulomb', 'xc')
PAIRS = {'K': ('K','neutral'), 'L2': ('L2','neutral'), 'L3': ('L3','neutral'),
         'KL2': ('K','L2'), 'KL3': ('K','L3'), 'split': ('L2','L3')}
LIMITS = dict(charge_error=1.e-7, orthogonality_error=1.e-7, energy_error_Eh=1.e-6,
              raw_residual_Eh=1.e-8, scaled_residual_Eh=1.e-10,
              grid_change_eV=.005, integration_error_eV=.02)
PROTOCOL = dict(version='xas-core-lines/1', model='point nucleus, spherical unpolarized RLDA',
                c_au=ra.NIST_C, Eh_eV=EV, rmin_bohr=1.e-9, rmax_bohr=48.,
                fit_to_experiment=False, eligible_for_material_ranking=False,
                metal_threshold=False, emission_intensity=False, edge_shift_applied=False,
                admission='atomic_diagnostic', limits=LIMITS,
                reference_source='NIST SRD 128, 2026-12-19, eV',
                columns={'theory':'free atom', 'direct':'solid edges and tabulated experimental lines',
                         'vapor':'vapor edges only'})
# SRD 128, eV in original precision including parenthetic uncertainties.
# Order K, L2, L3 edges, then KL2, KL3 transitions. No Combined entries.
ROWS = {
    'Ti': {
        'theory': ('4977.92(12)', '473.85(33)', '467.55(31)', '4504.07(44)', '4510.38(42)'),
        'direct': ('4964.58(15)', '454.31(25)', '454.31(25)', '4504.9201(94)', '4510.8991(94)'),
        'refs': ('1_{d}', '1_{d}', '1_{d}', '1,6,23_{d}', '1,6,23_{d}'),
    },
    'Fe': {
        'theory': ('7125.87(13)', '736.35(34)', '722.74(31)', '6389.51(46)', '6403.13(43)'),
        'direct': ('7110.747(20)', '720.74(31)', '707.46(30)', '6391.0264(99)', '6404.0062(99)'),
        'refs': ('13_{d}', '1_{d}', '1_{d}', '7_{d}', '7_{d}'),
    },
    'Cu': {
        'theory': ('8987.96(15)', '959.58(34)', '939.85(31)', '8028.38(48)', '8048.11(45)'),
        'direct': ('8980.476(20)', '952.68(11)', '933.04(10)', '8027.8416(26)', '8047.8227(26)'),
        'vapor': ('8987.89(50)', '959.70(50)', '939.50(50)'),
        'refs': ('13_{d}17_{v}', '1_{d}20_{v}', '1_{d}20_{v}', '7_{d}', '7_{d}'),
    },
    'Zr': {
        'theory': ('18008.15(26)', '2317.53(36)', '2233.28(32)', '15690.61(60)', '15774.87(54)'),
        'direct': ('17995.872(80)', '2305.36(63)', '2222.30(59)', '15690.645(50)', '15774.914(54)'),
        'refs': ('13_{d}', '1_{d}', '1_{d}', '3_{d}', '3_{d}'),
    },
    'Nb': {
        'theory': ('18990.67(27)', '2469.32(35)', '2375.01(30)', '16521.35(62)', '16615.65(56)'),
        'direct': ('18982.961(40)', '2464.37(72)', '2370.60(67)', '16521.28(33)', '16615.16(33)'),
        'refs': ('13_{d}', '1_{d}', '1_{d}', '1_{d}', '1_{d}'),
    },
    'Pd': {
        'theory': ('24357.63(36)', '3337.01(37)', '3180.38(32)', '21020.61(70)', '21177.25(64)'),
        'direct': ('24352.59(20)', '3330.35(13)', '3173.01(12)', '21020.15(22)', '21177.08(17)'),
        'refs': ('13_{d}', '1_{d}', '1_{d}', '1,5_{d}', '1,5_{d}'),
    },
}


def reference(symbol):
    result = {key: dict(zip(('K','L2','L3','KL2','KL3')[:len(values)],values,strict=True))
              for key,values in ROWS[symbol].items()}
    result['url'] = ('https://physics.nist.gov/cgi-bin/XrayTrans/search.pl?element='
                     +symbol+'&trans=All&units=eV')
    return result


def _record(a):
    if not a.converged:
        raise ArithmeticError('failed SCF')
    return dict(total_Eh=a.total_energy, spinor_Eh=promotion.energy_from_spinors(a),
                terms_Eh={k:getattr(a,k) for k in TERMS}, eps_Eh=a.eigenvalues,
                electrons=float(a.charges.sum()), occupations=a.occupations,
                core_hole=a.core_hole, raw_residual_Eh=float(a.raw_residual),
                scaled_residual_Eh=float(a.residual), orthogonality_error=a.orthogonality_error)


def _grid(z, n):
    states = {'neutral':_record(ra.solve(z, intervals=n, tol=1.e-10))}
    for key in lines.SHELLS:
        states[key] = _record(lines.solve(z, key, intervals=n))
    paths = {}
    if n == GRIDS[1]:
        for key in ('L2','L3'):
            paths[key] = [_record(lines.solve(z,key,intervals=n,fraction=t)) for t in PATH]
    return dict(intervals=n, states=states, paths=paths)


def _differences(states, term=None):
    def energy(key):
        return states[key]['total_Eh'] if term is None else states[key]['terms_Eh'][term]
    return {k:(energy(a)-energy(b))*EV for k,(a,b) in PAIRS.items()}


def _limit(lower, upper):
    return {k:(4*upper[k]-v)/3. for k,v in lower.items()}


def _compare(symbol, values):
    ref = reference(symbol)
    residual, closure = {}, {}
    for field in PROTOCOL['columns']:
        if field not in ref:
            continue
        x = {k:float(v.split('(')[0]) for k,v in ref[field].items()}
        if 'KL3' in x:
            x['split'] = x['KL3']-x['KL2']
            # Tabulated edge differences need not equal observed transition energies.
            closure[field] = {k:x['K']-x[k[1:]]-x[k] for k in ('KL2','KL3')}
        residual[field] = {k:values[k]-v for k,v in x.items()}
    return dict(reference=ref, residual_eV=residual, reference_edge_minus_line_eV=closure)


def _require(ok, cause):
    if not ok:
        raise ValueError(cause)


def _check_state(s, z, shell, fraction, metrics):
    expected = lines.occupations(z, shell, fraction)
    keys = {'terms_Eh','total_Eh','spinor_Eh','eps_Eh','electrons','occupations',
            'core_hole','raw_residual_Eh','scaled_residual_Eh','orthogonality_error'}
    _require(set(s)==keys and set(s['terms_Eh'])==set(TERMS)
             and s['occupations']==expected and set(s['eps_Eh'])==set(expected)
             and s['core_hole']==2.-expected['1s1/2'], 'wrong configuration or hole')
    eps = s['eps_Eh']
    _require(all(-ra.NIST_C**2 < e < 0. for e in eps.values())
             and eps['1s1/2'] < eps['2p1/2'] < eps['2p3/2'], 'wrong branch')
    for k in ('orthogonality_error','raw_residual_Eh','scaled_residual_Eh'):
        _require(s[k] >= 0., 'negative residual')
        metrics[k] = max(metrics[k],s[k])
    metrics['charge_error'] = max(metrics['charge_error'],
                                  abs(s['electrons']-(z-int(shell!='neutral'))))
    metrics['energy_error_Eh'] = max(metrics['energy_error_Eh'],
        abs(sum(s['terms_Eh'][k] for k in TERMS)-s['total_Eh']), abs(s['total_Eh']-s['spinor_Eh']))


def _analyze(symbol, grid, metrics):
    z = lines.ELEMENTS[symbol]
    _require(len(grid)==len(GRIDS),'missing grid')
    integral = {}
    for row,n in zip(grid,GRIDS,strict=True):
        states, paths = row['states'], row['paths']
        _require(set(row)=={'intervals','states','paths'} and row['intervals']==n
                 and set(states)=={'neutral','K','L2','L3'}
                 and set(paths)==({'L2','L3'} if n==GRIDS[1] else set()), 'inconsistent grid')
        for key, state in states.items():
            _check_state(state,z,key,1.,metrics)
        for key, path in paths.items():
            _require(len(path)==len(PATH),'missing path states')
            for s,t in zip(path,PATH,strict=True):
                _check_state(s,z,key,t,metrics)
            series = [states['K'], *path, states[key]]
            deriv = [s['eps_Eh'][lines.SHELLS[key]]-s['eps_Eh']['1s1/2'] for s in series]
            # -dE/dt for a transfer 2p -> 1s at fixed total electron number.
            value = sum(w*x for w,x in zip((1,4,2,4,1),deriv,strict=True))*EV/12
            exact = _differences(states)['K'+key]
            integral['K'+key] = dict(direct_eV=exact, simpson_eV=value, midpoint_eV=deriv[2]*EV)
            metrics['integration_error_eV'] = max(metrics['integration_error_eV'],abs(exact-value))
    raw = [_differences(r['states']) for r in grid]
    coarse, fine = _limit(*raw[:2]), _limit(*raw[1:])
    changes = {k:abs(fine[k]-v) for k,v in coarse.items()}
    metrics['grid_change_eV'] = max(metrics['grid_change_eV'],max(changes.values()))
    terms = {k:_limit(*(_differences(r['states'],k) for r in grid[1:])) for k in TERMS}
    return dict(Z=z, grid=grid, raw_eV=raw, extrapolated_eV=fine, grid_change_eV=changes,
                extrapolated_terms_eV=terms, fixed_charge_integral=integral,
                **_compare(symbol,fine))


def _build(grids):
    _require(set(grids)==set(lines.ELEMENTS),'wrong elements')
    metrics = dict.fromkeys(LIMITS, 0.)
    cases = {s:_analyze(s,grids[s],metrics) for s in grids}
    return dict(deepcopy(PROTOCOL), cases=cases,metrics=metrics,passed=all(metrics[k]<v for k,v in LIMITS.items()))


def run():
    return _build({s:[_grid(z,n) for n in GRIDS] for s,z in lines.ELEMENTS.items()})


def _finite(tree, *, root=False):
    if type(tree) is dict:
        for key, value in tree.items():
            if type(value) is bool:
                _require(root and (key=='passed' or type(PROTOCOL.get(key)) is bool),
                         'boolean outside status or protocol')
            else:
                _finite(value)
    elif type(tree) is list:
        for value in tree:
            _finite(value)
    else:
        _require(type(tree) is str or type(tree) in (int,float) and math.isfinite(tree),
                 'nonfinite evidence')


def verify(report, *, recompute=False):
    """Reconstruct all scalar diagnostics. Optionally repeat every SCF independently."""
    try:
        _finite(report,root=True)
        grids = {s:case['grid'] for s,case in report['cases'].items()}
        rebuilt = _build(grids)
        _require(rebuilt['passed'] and report['passed'] is True, 'numerical gate not met')
        _require(report==rebuilt and all(type(report[k]) is type(v) for k,v in PROTOCOL.items()),
                 'inconsistent protocol, external data or numerical summary')
        if recompute:
            for name, grid in grids.items():
                for row in grid:
                    actual = _grid(lines.ELEMENTS[name],row['intervals'])
                    _finite(actual)
                    for key, state in row['states'].items():
                        _replay(state,actual['states'][key])
                    for key, path in row['paths'].items():
                        for a,b in zip(path,actual['paths'][key],strict=True):
                            _replay(a,b)
    except (KeyError, IndexError, TypeError, AttributeError, OverflowError) as exc:
        raise ValueError('invalid report') from exc
    return True


def _replay(a,b):
    for k in ('total_Eh','spinor_Eh'):
        _require(abs(a[k]-b[k]) < 1.e-7,'SCF replay mismatch')
    for group in ('terms_Eh','eps_Eh'):
        _require(all(abs(a[group][k]-v)<1.e-6 for k,v in b[group].items()),'SCF term mismatch')


if __name__ == '__main__':
    print(json.dumps(run(), indent=2, sort_keys=True, allow_nan=False))
