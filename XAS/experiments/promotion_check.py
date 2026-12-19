"""Compare charged and compensated K holes without reading experimental data."""
import json
import math
import numpy as np

from src import promotion as p, rel_atom as ra
from src.hydrogen import HARTREE_TO_EV as EV

# NIST SRD 141, neutral atoms, RLDA column, energies in Eh.
NIST = {'Zr': (40, -3590.981773, -651.299693), 'Nb': (41, -3811.664288, -687.191097)}
PRIMARY = (1200, 2400, 4800)
ALTERNATE = (2400, 4800)
FRACTIONS = (0., .25, .5, .75, 1.)
STATUS = dict(version='xas-promotion/1', model='spherical point nucleus RLDA, 1s hole',
              metal_threshold=False, fit_to_experiment=False, compensation_E1_allowed=False,
              eligible_for_material_ranking=False, passed=True, admission='atomic_diagnostic')
LIMITS = dict(grid_change_eV=.005, boundary_change_eV=.005,
              charge_error=1.e-7, orthogonality_error=1.e-7,
              residual_Eh=1.e-8, scaled_residual_Eh=1.e-10, energy_error_Eh=1.e-6,
              nist_error_Eh=1.e-4, integration_error_eV=.01)


def _require(ok, message):
    if not ok:
        raise ValueError(message)


def _state(a):
    _require(a.converged, 'nonconverged atomic endpoint')
    return dict(total_Eh=a.total_energy, direct_total_Eh=p.energy_from_spinors(a),
                eps_1s_Eh=a.eps_1s, electrons=float(a.charges.sum()),
                f1s=a.occupations['1s1/2'], f4d_3=a.occupations['4d3/2'],
                f4d_5=a.occupations['4d5/2'], f5s=a.occupations['5s1/2'],
                d3_Eh=a.eigenvalues['4d3/2'], d5_Eh=a.eigenvalues['4d5/2'],
                s1_Eh=a.eigenvalues['5s1/2'],
                max_occupied_Eh=max(a.eigenvalues.values()),
                residual_Eh=a.raw_residual, scaled_residual_Eh=a.residual,
                orthogonality_error=a.orthogonality_error,
                tail_rV_Eh_bohr=float(a.r[-1]*a.v[-1]))


def _grid(z, n, alternate=False):
    domain = dict(rmin=1.e-10,rmax=68.) if alternate else dict(rmin=1.e-9,rmax=48.)
    settings = dict(intervals=n, tol=1.e-10, **domain)
    base = ra.solve(z, **settings)
    charged = ra.solve(z, core_hole=1., **settings)
    states = {'ground':_state(base), 'charged':_state(charged)}
    paths = {}
    for shell in p.ALLOWED[z]:
        series = [charged]
        fractions = (0.,1.) if alternate else FRACTIONS
        for f in fractions[1:]:
            state = p.solve(z, shell, f, **settings)
            series.append(state)
            states[f'{shell}_{f:g}'] = _state(state)
        endpoint = series[-1]
        # Log-grid cumulative charge, at fixed physical radii, diagnostic only.
        radii = np.array([.25, 1., 2., 4., 8., 16.])
        cumulative = np.cumsum(endpoint.charges-charged.charges)
        centers = endpoint.r*np.exp(.5*endpoint.weights[0]/endpoint.r[0])
        paths[shell] = dict(fractions=list(fractions),
                            orbital_derivative_Eh=[p.slope(s,shell) for s in series],
                            frozen_Eh=p.frozen_energy(charged,shell),
                            radii_bohr=radii.tolist(),
                            delta_enclosed_electrons=np.interp(radii,centers,cumulative).tolist())
    return dict(intervals=n, **domain, states=states, paths=paths)


def _observables(row, shell):
    states, path = row['states'], row['paths'][shell]
    initial, charged, neutral = [states[k]['total_Eh'] for k in ('ground','charged',shell+'_1')]
    result = dict(ionization_eV=(charged-initial)*EV, attachment_eV=(charged-neutral)*EV,
                  neutral_delta_eV=(neutral-initial)*EV,
                  frozen_attachment_eV=(charged-path['frozen_Eh'])*EV,
                  relaxation_eV=(path['frozen_Eh']-neutral)*EV,
                  eps1s_response_eV=(states[shell+'_1']['eps_1s_Eh']-states['charged']['eps_1s_Eh'])*EV)
    if len(path['fractions']) == 5:
        a,b,c,d,e = path['orbital_derivative_Eh']
        result.update(midpoint_attachment_eV=-c*EV, simpson3_attachment_eV=-(a+4*c+e)*EV/6,
                      simpson5_attachment_eV=-(a+4*b+2*c+4*d+e)*EV/12)
    return result


def _extrapolate(a,b):
    return {k:(4*b[k]-v)/3 for k,v in a.items()}


def _extrap(rows, shell):
    return _extrapolate(*(_observables(r,shell) for r in rows[-2:]))


def _check_state(s, z, shell, f, metrics):
    _require(all(type(x) in (float,int) and math.isfinite(x) for x in s.values()),
             'nonfinite state')
    hole = int(shell != 'ground')
    d0, s0 = (2.,2.) if z == 40 else (4.,1.)
    d, valence_s = d0+f*(shell=='4d'), s0+f*(shell=='5s')
    expected = dict(f1s=2.-hole, f4d_3=.4*d, f4d_5=.6*d, f5s=valence_s)
    _require(all(abs(s[k]-v)<1.e-10 for k,v in expected.items()) and s['f5s'] <= 2.,
             'wrong filling')
    _require(-ra.NIST_C**2 < s['eps_1s_Eh'] < s['max_occupied_Eh'] < 0.,
             'wrong energy branch')
    metrics['charge_error'] = max(metrics['charge_error'],abs(s['electrons']-(z-hole+f)))
    metrics['energy_error_Eh'] = max(metrics['energy_error_Eh'],abs(s['total_Eh']-s['direct_total_Eh']))
    for k in ('residual_Eh','scaled_residual_Eh','orthogonality_error'):
        _require(s[k] >= 0., 'invalid residual')
        metrics[k] = max(metrics[k],s[k])


def _check_grid(row,z,n,alternate,metrics):
    _require(row['intervals'] == n and (row['rmin'],row['rmax']) ==
             ((1.e-10,68.) if alternate else (1.e-9,48.)), 'wrong grid or boundary')
    fractions = (0.,1.) if alternate else FRACTIONS
    _require(set(row['paths']) == set(p.ALLOWED[z]), 'wrong channels')
    states = row['states']
    wanted = {'ground':('ground',0.), 'charged':('charged',0.)}
    for shell, path in row['paths'].items():
        wanted.update({f'{shell}_{f:g}':(shell,f) for f in fractions[1:]})
        _require(path['fractions'] == list(fractions)
                 and len(path['orbital_derivative_Eh']) == len(fractions)
                 and all(math.isfinite(e) and e<0. for e in path['orbital_derivative_Eh'])
                 and math.isfinite(path['frozen_Eh']), 'invalid occupation path')
        for f, derivative in zip(fractions,path['orbital_derivative_Eh'],strict=True):
            s = states['charged' if not f else f'{shell}_{f:g}']
            eps = .4*s['d3_Eh']+.6*s['d5_Eh'] if shell == '4d' else s['s1_Eh']
            _require(abs(derivative-eps) < 1.e-10, 'wrong occupation derivative')
        _require(path['radii_bohr'] == [.25,1.,2.,4.,8.,16.]
                 and len(path['delta_enclosed_electrons']) == 6
                 and all(math.isfinite(x) for x in path['delta_enclosed_electrons']),
                 'invalid charge diagnostic')
        if not alternate:
            values = _observables(row,shell)
            err = abs(values['simpson5_attachment_eV']-values['attachment_eV'])
            metrics['integration_error_eV'] = max(metrics['integration_error_eV'],err)
    _require(set(states)==set(wanted),'missing states')
    for key, (shell,f) in wanted.items():
        _check_state(states[key],z,shell,f,metrics)


def _metrics(cases):
    metrics = {key:0. for key in LIMITS}
    _require(set(cases)==set(NIST),'missing atoms')
    for name, (z,total,eps) in NIST.items():
        case = cases[name]
        _require(case['Z']==z and set(case['extrapolated'])==set(p.ALLOWED[z]),'atom identity')
        primary, alternate = case['primary'], case['alternate']
        for alt, rows, sizes in [(False,primary,PRIMARY),(True,alternate,ALTERNATE)]:
            _require(len(rows)==len(sizes),'missing grid')
            for row,n in zip(rows,sizes,strict=True):
                _check_grid(row,z,n,alt,metrics)
        ground = [row['states']['ground'] for row in primary[-2:]]
        for k,truth in [('total_Eh',total),('eps_1s_Eh',eps)]:
            val = (4*ground[1][k]-ground[0][k])/3
            metrics['nist_error_Eh'] = max(metrics['nist_error_Eh'],abs(val-truth))
        for shell in p.ALLOWED[z]:
            fine = _extrap(primary,shell)
            coarse = _extrap(primary[:2],shell)
            other = _extrap(alternate,shell)
            saved = case['extrapolated'][shell]
            _require(set(saved) == set(fine) and all(abs(saved[k]-v) < 1.e-8 for k,v in fine.items()),
                     'inconsistent energy limits')
            for k in ('ionization_eV','attachment_eV','neutral_delta_eV','relaxation_eV',
                      'frozen_attachment_eV','eps1s_response_eV'):
                metrics['grid_change_eV'] = max(metrics['grid_change_eV'],abs(fine[k]-coarse[k]))
                metrics['boundary_change_eV'] = max(metrics['boundary_change_eV'],abs(fine[k]-other[k]))
    return metrics


def _p_grid(z, reference, alternate=False):
    """Occupy 5p instead of a compensation shell, keeping its own charged solution."""
    n = reference['intervals']
    fractions = (0.,1.) if alternate else FRACTIONS
    states = {'ground':reference['states']['ground']}
    deriv = []
    for f in fractions:
        a = p.p_channel(z, f, intervals=n, rmin=reference['rmin'],rmax=reference['rmax'])
        if f == 0.:
            frozen = p.frozen_energy(a,'5p')
        row = _state(a)
        row.update(f5p_1=a.occupations['5p1/2'], f5p_3=a.occupations['5p3/2'],
                   p1_Eh=a.eigenvalues['5p1/2'], p3_Eh=a.eigenvalues['5p3/2'])
        states['charged' if f==0. else f'5p_{f:g}'] = row
        deriv.append(sum(a.eigenvalues[k]*w for k,w in p.P_WEIGHTS.items()))
    path = dict(fractions=list(fractions), orbital_derivative_Eh=deriv, frozen_Eh=frozen,
                radial_squared_bohr2=p.p_radial_squared(a))
    return dict(intervals=n, states=states, paths={'5p':path})


def _p_metrics(cases, controls):
    stats = {k:0. for k in LIMITS if k!='nist_error_Eh'}
    stats.update(charged_difference_Eh=0., radial_relative_change=0.)
    _require(set(controls)==set(cases),'missing 5p control')
    for name, case in cases.items():
        z = case['Z']
        control = controls[name]
        _require(control['angular_E1_allowed'] is True and control['intensity_calculated'] is False,
                 'wrong interpretation of p control')
        for region in ('primary','alternate'):
            fractions = FRACTIONS if region=='primary' else (0.,1.)
            for row,ref in zip(control[region], case[region],strict=True):
                states = row['states']
                expected = {'ground','charged'} | {f'5p_{f:g}' for f in fractions[1:]}
                _require(set(states)==expected and row['intervals']==ref['intervals']
                         and states['ground']==ref['states']['ground'],
                         '5p grid mismatch')
                stats['charged_difference_Eh'] = max(stats['charged_difference_Eh'],
                    abs(states['charged']['total_Eh']-ref['states']['charged']['total_Eh']))
                path = row['paths']['5p']
                _require(path['fractions']==list(fractions)
                         and set(path['radial_squared_bohr2'])==set(p.P_WEIGHTS)
                         and all(0. < x < 1. for x in path['radial_squared_bohr2'].values()),'5p evidence')
                for f, slope in zip(fractions,path['orbital_derivative_Eh'],strict=True):
                    state = states['charged' if not f else f'5p_{f:g}']
                    _check_state(state,z,'5p',f,stats)
                    _require(abs(state['f5p_1']-f/3)<1.e-10 and abs(state['f5p_3']-2*f/3)<1.e-10
                             and max(state['p1_Eh'],state['p3_Eh'])<0.
                             and abs(slope-(state['p1_Eh']+2*state['p3_Eh'])/3)<1.e-10,
                             'incorrect p occupation or slope')
                if region=='primary':
                    row_energy = _observables(row,'5p')
                    error = abs(row_energy['simpson5_attachment_eV']-row_energy['attachment_eV'])
                    stats['integration_error_eV'] = max(stats['integration_error_eV'],error)
        fine = _extrap(control['primary'],'5p')
        coarse = _extrap(control['primary'][:2],'5p')
        boundary = _extrap(control['alternate'],'5p')
        _require(set(fine)==set(control['extrapolated']) and
                 all(abs(control['extrapolated'][k]-v)<1.e-8 for k,v in fine.items()),'wrong 5p energy')
        for k in boundary:
            stats['grid_change_eV'] = max(stats['grid_change_eV'],abs(fine[k]-coarse[k]))
            stats['boundary_change_eV'] = max(stats['boundary_change_eV'],abs(fine[k]-boundary[k]))
        def radial(rows):
            return _extrapolate(*(row['paths']['5p']['radial_squared_bohr2'] for row in rows[-2:]))
        fine_r = radial(control['primary'])
        _require(set(fine_r)==set(control['radial_squared_bohr2']) and
                 all(abs(control['radial_squared_bohr2'][k]/v-1)<1.e-9 for k,v in fine_r.items()),
                 'altered 5p radial factors')
        for other in (radial(control['primary'][:2]),radial(control['alternate'])):
            for k,v in fine_r.items():
                stats['radial_relative_change'] = max(stats['radial_relative_change'],abs(other[k]/v-1))
    return stats


P_LIMITS = {k:v for k,v in LIMITS.items() if k!='nist_error_Eh'}
P_LIMITS.update(charged_difference_Eh=1.e-7, radial_relative_change=.001)


def _p_control(case):
    primary = [_p_grid(case['Z'],row) for row in case['primary']]
    alternate = [_p_grid(case['Z'],row,True) for row in case['alternate']]
    radial = _extrapolate(*(row['paths']['5p']['radial_squared_bohr2'] for row in primary[-2:]))
    return dict(primary=primary, alternate=alternate, angular_E1_allowed=True,
                intensity_calculated=False, extrapolated=_extrap(primary,'5p'),
                radial_squared_bohr2=radial)


def verify(report):
    """Check numerical criteria and reconstruct differences using only the public report."""
    expected = {'cases','limits','metrics','p_controls','p_limits','p_metrics','Eh_eV','c_au'}
    _require(set(report) == set(STATUS) | expected
             and all(type(report[k]) is type(v) and report[k]==v for k,v in STATUS.items())
             and report['limits']==LIMITS and report['Eh_eV']==EV and report['c_au']==ra.NIST_C,
             'wrong protocol or scope')
    metrics = _metrics(report['cases'])
    _require(set(report['metrics'])==set(metrics)
             and all(abs(report['metrics'][k]-v)<1.e-9 and v<LIMITS[k] for k,v in metrics.items()),
             'failed numerical checks')
    extra = _p_metrics(report['cases'],report['p_controls'])
    _require(report['p_limits']==P_LIMITS and set(extra)==set(report['p_metrics'])
             and all(abs(report['p_metrics'][k]-v)<1.e-9 and v<P_LIMITS[k] for k,v in extra.items()),
             'failed 5p checks')
    return True


def run():
    cases = {}
    for name, (z,_,_) in NIST.items():
        rows = [_grid(z,n) for n in PRIMARY]
        alternate = [_grid(z,n,True) for n in ALTERNATE]
        cases[name] = dict(Z=z, primary=rows, alternate=alternate,
                           extrapolated={d:_extrap(rows,d) for d in p.ALLOWED[z]})
    report = dict(STATUS, Eh_eV=EV, c_au=ra.NIST_C, cases=cases,
                  limits=LIMITS, metrics=_metrics(cases))
    report['passed'] = all(report['metrics'][k]<v for k,v in LIMITS.items())
    controls = {name:_p_control(case) for name,case in cases.items()}
    extra = _p_metrics(cases,controls)
    report.update(p_controls=controls, p_metrics=extra, p_limits=P_LIMITS)
    report['passed'] &= all(extra[k]<v for k,v in P_LIMITS.items())
    if report['passed']:
        verify(report)
    return report


if __name__ == '__main__':
    print(json.dumps(run(), indent=2, sort_keys=True, allow_nan=False))
