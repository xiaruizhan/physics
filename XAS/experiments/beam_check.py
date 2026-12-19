"""Retrospective bandwidth stress test. Only the nine already opened scans."""
import argparse
import json
from pathlib import Path
import re

import numpy as np

from src import beam_response as beam
from src.atomic_foil import sections_e1
from . import foils_check as foil, niobium, paths_check as paths, pf_inputs, pf_main, zirconium as zr

STATUS = dict(version='xas-beam/1', retrospective=True, measured_passband=False,
              energy_shift_eV=0., fit_to_experiment=False, verified_blank=False,
              eligible_for_material_ranking=False, independent_validation=False,
              passed=True, admission='diagnostic_only')
WIDTHS = {'BL5S1': 1./7000., 'BL9C': 2.e-4}
BANDS = {'one_width': (1., 0.), 'three_widths': (3., 0.), 'three_widths_leak': (3., .01)}
# The wider 18.9-19.1 keV Zr region covers both the Aichi far and PF transfer windows.
SUPPORTS = {'Nb': {'near_edge': (18918., 19103., .025), 'anchor_window': (19982., 20018., .125)},
            'Zr': {'near_edge': (17930., 18115., .025), 'far_edge': (18880., 19103., .125)}}
NB = (3920, 3921, 3918, 3922, 3919)
ZR = (3950, 3951)
PF = (3639, 3640)


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _inputs(root):
    """Native x, frozen upstream times transfer ratio, original downstream y."""
    folder = root/'源数据/日本/nims_mdr_xdi'
    header, (xb, _, b1, b2) = foil.read(folder, NB[0])
    sources = {NB[0]: folder/foil.RECORDS[NB[0]]/'spectrum_source.dat'}
    rows = {}
    for k in NB[1:]:
        h, (x, _, u, y) = foil.read(folder, k)
        foil.transfer_guard(header, h)
        sources[k] = folder/foil.RECORDS[k]/'spectrum_source.dat'
        rows[k] = {w: (x[m], foil.predict_ref(xb, b1, b2, x[m], u[m], np.ones(m.sum())), y[m])
                   for w, m in niobium.select(x).items()}
    d = zr._inputs(root)
    zr._validate(d)
    y = zr._open_target(root)
    rows[3951] = {w: (d.energy[m], foil.predict_ref(d.blank_energy, d.blank_i1, d.blank_i2,
                    d.energy[m], d.i1[m], np.ones(m.sum())), y[m])
                  for w, m in zr.select(d.energy).items()}
    sources.update({k: zr._data_path(root, k) for k in ZR})
    pf = pf_inputs.load_inputs(root)
    idx = pf_main.grid(pf)
    x = pf.nb_energy[idx]
    rows[3639] = {'near_edge': (x, pf.nb_i0[idx]*pf_main.ratio(pf, x), pf_inputs.open_target(root)[idx])}
    sources.update({k: pf_inputs._path(root, k) for k in PF})
    return rows, {str(k): _metadata(k, path) for k, path in sources.items()}


def _metadata(key, path):
    from hashlib import sha256
    cmd, observed, time = np.loadtxt(path, skiprows=14, usecols=(0, 1, 2), comments='\x1a').T
    d = pf_inputs.D_ANGSTROM if key in PF else zr.SI_D_A
    x = foil.bragg(observed, d)
    delta = foil.bragg(cmd, d)-x
    record = dict(sha256=sha256(path.read_bytes()).hexdigest(), geometry='Si(111)', d_A=d,
                  raw_rows=int(x.size), median_step_eV=float(np.median(np.diff(x))),
                  max_abs_command_minus_observed_eV=float(np.max(abs(delta))),
                  row_time_field_s=float(time[0]))
    _require(np.all(time == time[0]), 'unexpected dwell')
    if key not in PF:
        md = json.loads((path.parent/'metadata.json').read_bytes())
        me = md['measurement']
        _require(md['instrument']['monochromator']['detail'] ==
                 {'crystal_material':'Si','crystal_plane':'(111)','crystal_d':d,'crystal_d_unit':'A'},
                 'changed monochromator')
        text = me['energy_calibration']['calibration_position']
        match = re.fullmatch(r'Cu pre-edge peak apex calibrated to 12\.7183 deg \(([\d.]+) eV\)', text)
        _require(match, 'unexpected energy calibration label')
        record.update(Cu_reported_eV=float(match.group(1)),
                      Cu_Bragg_at_12_7183_deg_eV=float(foil.bragg(np.array([12.7183]), d)[0]),
                      planned_rows=me['section']['blocks'][0]['sampling_number'])
    return record


def _curves(rows, previous):
    """Solve once per atom. Retain every native query as a theoretical knot."""
    curves, checks = {}, {}
    for el, number in [('Nb',41), ('Zr',40)]:
        onset = previous[el]['threshold_eV']
        grids, coarse, windows = {}, {}, {}
        for w, (lo, hi, step) in SUPPORTS[el].items():
            native = [vals[w][0] for k, vals in rows.items()
                      if w in vals and (k == 3951) == (el == 'Zr')]
            if el == 'Zr' and w == 'far_edge':
                native.append(rows[3639]['near_edge'][0])
            # Resolve the very steep onset of the neutral-field p continuum.
            extra = (onset+np.r_[0., np.geomspace(.00001, .02, 65), np.linspace(.022, 2., 990)]
                     if w == 'near_edge' else np.array([]))
            regular = np.linspace(lo, hi, round((hi-lo)/step)+1)
            grids[w] = np.unique(np.concatenate([regular, extra, *native]))
            coarse[w] = np.searchsorted(grids[w], np.unique(np.concatenate([regular[::2], extra[::2], *native])))
            windows[w] = (lo, hi)
        cross, info = sections_e1(number, windows, grids)
        _require(abs(info['delta_scf_eV']-onset) < .00001, 'changed ionization threshold')
        checks[el] = dict(threshold_eV=info['delta_scf_eV'],
                          background_max_rel=max(info['non_K_interpolation_max_relative_error'].values()))
        for w, grid in grids.items():
            f = niobium.nb_transmission if el == 'Nb' else zr.transmission
            curves[(el,w,'BL5S1')] = grid, f(cross[w]), coarse[w]
            if (el,w) in [('Nb','near_edge'),('Zr','far_edge')]:
                curves[(el,w,'BL9C')] = grid, np.exp(-pf_main.depth(el, cross[w])), coarse[w]
    return curves, checks


def _predict(x, control, curves, k, window, coarse):
    station = 'BL9C' if k == 3639 else 'BL5S1'
    target = 'Zr' if k == 3951 else 'Nb'
    width = x*WIDTHS[station]

    def project(el, region):
        grid, t, indices = curves[el,region,station]
        if coarse:
            grid, t = grid[indices], t[indices]
        _require(np.array_equal(grid[np.searchsorted(grid,x)], x), 'missing native knot')
        avg, log_first = beam.gaussian(grid, t, x, width)
        _require(np.all(avg >= log_first - 1.e-12), 'Jensen check failed')
        intervals = {name: beam.support(grid, t, x, width*r, leakage=leak)
                     for name, (r, leak) in BANDS.items()}
        return np.array([np.interp(x, grid, t), avg, log_first]), intervals

    vals, bounds = project(target, window)
    den, limits = project('Zr', 'far_edge') if station == 'BL9C' else (1., {})
    preds = control*vals/den
    ranges = {name: beam.transfer(control, interval, limits.get(name)) for name, interval in bounds.items()}
    return preds, ranges


def _summary(y, pred, limits, mask):
    point, gaussian, log_first = pred[:,mask]
    ref = y[mask]
    _require(ref.size and np.isfinite(pred).all() and np.all(pred > 0.), 'bad prediction')
    return dict(rows=int(ref.size), point_mare=float(np.mean(abs(point/ref-1))),
                gaussian_mare=float(np.mean(abs(gaussian/ref-1))),
                log_first_max_relative_difference=float(np.max(abs(log_first/gaussian-1))),
                **{name: beam.incompatibility(ref, lo[mask], hi[mask]) for name,(lo,hi) in limits.items()})


def run(root, *, local_points=None):
    rows, sources = _inputs(Path(root))
    previous = paths._saved('paths')['cases']
    curves, atom = _curves(rows, previous)
    targets, traces = {}, {}
    change = 0.
    for k, windows in rows.items():
        el = 'Zr' if k == 3951 else 'Nb'
        result = targets[str(k)] = {}
        for w, (x, control, y) in windows.items():
            pred, intervals = _predict(x, control, curves, k, w, False)
            other, coarse = _predict(x, control, curves, k, w, True)
            a = np.vstack([pred, *intervals.values()])
            b = np.vstack([other, *coarse.values()])
            change = max(change, float(np.max(abs(b/a-1.))))
            row = result[w] = _summary(y, pred, intervals, np.ones(len(x),bool))
            if local_points is not None:
                traces.setdefault(str(k), {})[w] = dict(
                    energy_eV=x.tolist(), observed=y.tolist(), control=control.tolist(),
                    point=pred[0].tolist(), gaussian=pred[1].tolist(), log_first=pred[2].tolist(),
                    **{name: dict(low=lo.tolist(), high=hi.tolist()) for name,(lo,hi) in intervals.items()})
            if w == 'near_edge':
                gap = (x >= previous[el]['threshold_eV']) & (x < paths.EDGE[el])
                row['gap'] = _summary(y, pred, intervals, gap)
    report = dict(STATUS, relative_width_scenario=WIDTHS, atom=atom, sources=sources,
                  max_relative_grid_change=change, targets=targets)
    verify(report)
    if local_points is not None:
        out = Path(local_points)
        _require(out.parent.is_dir() and not out.resolve().is_relative_to(paths.ROOT.parent)
                 and not out.exists() and not out.is_symlink(), 'private path outside repository only')
        with out.open('x', encoding='utf-8') as stream:
            json.dump(traces, stream, allow_nan=False, separators=(',', ':'))
    return report


def _nonnegative(v):
    return type(v) in (int, float) and np.isfinite(v) and v >= 0.


def _score(row, original):
    count, point = original['rows'], original.get('mare', original.get('MARE'))
    _require(type(row['rows']) is int and row['rows'] == count, 'changed row count')
    _require(all(_nonnegative(row[n]) for n in ('point_mare','gaussian_mare','log_first_max_relative_difference'))
             and abs(row['point_mare'] - point) < 1.e-5, 'invalid or changed point baseline')
    for name in BANDS:
        d = row[name]
        _require(type(d['outside']) is int and 0 <= d['outside'] <= count
                 and _nonnegative(d['mare_floor']) and _nonnegative(d['common_gain_max_abs_log_floor'])
                 and _nonnegative(d['common_gain_mean_abs_log_floor'])
                 and d['common_gain_mean_abs_log_floor'] <= d['common_gain_max_abs_log_floor'] + 1.e-12
                 and d['mare_floor'] <= row['point_mare'] + 1.e-12
                 and (d['outside'] == 0) == (d['mare_floor'] == 0), 'impossible envelope')
    # +/-3 FWHM contains the entire Gaussian truncated at +/-6 standard deviations.
    _require(row['three_widths']['mare_floor'] <= row['gaussian_mare']+1.e-12,
             'Gaussian outside its own support')
    for name in row['one_width']:
        _require(row['one_width'][name]+1.e-12 >= row['three_widths'][name]
                 >= row['three_widths_leak'][name]-1.e-12, 'nested supports disagree')


def verify(report):
    """Offline aggregate consistency with already published paths and PF evidence."""
    fields = {'relative_width_scenario','atom','sources','max_relative_grid_change','targets'}
    _require(set(report) == set(STATUS) | fields and report['relative_width_scenario'] == WIDTHS
             and all(type(report[n]) is type(v) and report[n] == v for n, v in STATUS.items()),
             'incorrect scope or relative widths')
    _require(_nonnegative(report['max_relative_grid_change']) and report['max_relative_grid_change'] < .001,
             'grid unresolved')
    previous = paths._saved('paths')['cases']
    pf = paths._saved('pf-reveal')
    hashes = {k: v['archived_file_sha256'] for k,v in pf['source_records'].items()}
    baselines = {'3639': {'near_edge': {**pf['scores']['near_edge'],'gap':pf['scores']['gap']}}}
    _require(set(report['atom']) == set(previous), 'wrong atoms')
    for el, case in previous.items():
        checks = report['atom'][el]
        _require(abs(checks['threshold_eV']-case['threshold_eV']) < 1.e-5
                 and _nonnegative(checks['background_max_rel']) and checks['background_max_rel'] < .0001,
                 'theory mismatch')
        hashes.update(case['source_sha256'])
        baselines.update(case['targets'])
    _require(set(report['sources']) == set(hashes) and set(report['targets']) == set(baselines),
             'unexpected inputs or targets')
    for k, digest in hashes.items():
        source = report['sources'][k]
        is_pf = int(k) in PF
        n = pf_inputs.RECORDS[int(k)].rows if is_pf else 3820 if int(k) in NB else 4245
        _require(source['sha256'] == digest and source['geometry'] == 'Si(111)'
                 and source['raw_rows'] == n and source['d_A'] == (pf_inputs.D_ANGSTROM if is_pf else zr.SI_D_A)
                 and 0 < source['median_step_eV'] < 1 and 0 < source['row_time_field_s'] <= 1.
                 and _nonnegative(source['max_abs_command_minus_observed_eV']), 'changed input')
        if not is_pf:
            _require(source['planned_rows'] == n+2 and 8980 < source['Cu_reported_eV'] < 8981
                     and abs(source['Cu_Bragg_at_12_7183_deg_eV']-8980.31057743) < 1.e-6, 'calibration mismatch')
    for k, windows in baselines.items():
        target = report['targets'][k]
        _require(set(target) == set(windows), 'changed windows')
        for w, ref in windows.items():
            _score(target[w], ref)
            if w == 'near_edge':
                gap = ref['gap'] if k == '3639' else ref['bands']['gap']
                _score(target[w]['gap'], gap)
    return True


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--atlas-root', type=Path, required=True)
    parser.add_argument('--local-points', type=Path)
    args = parser.parse_args()
    print(json.dumps(run(args.atlas_root, local_points=args.local_points),
                     indent=2, sort_keys=True, allow_nan=False))
