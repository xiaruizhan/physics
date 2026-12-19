"""Retrospective two-path contrasts for seven previously revealed Aichi scans."""
import argparse
from io import BytesIO
import json
import math
from pathlib import Path

import numpy as np

from . import foils_check as foil, niobium, spinor_check, zirconium as zr, zr_evidence
from src import rel_atom, spinor


ROOT = Path(__file__).resolve().parents[1]
KEYS = {'Nb': (3920, 3921, 3918, 3922, 3919), 'Zr': (3950, 3951)}
EDGE = {'Nb': 18985.6, 'Zr': 17997.6}
LOGS = ('C', 'M', 'P')
BANDS = ('below', 'gap', 'above')
SCHEMA = {'version': 'xas-foil-paths/1', 'retrospective': True, 'verified_blank': False,
          'same_foil_verified': False, 'fit_to_experiment': False,
          'eligible_for_material_ranking': False, 'independent_validation': False,
          'admission': None, 'passed': True,
          'scope': 'Revealed scans only. Natural log ratios. Numerical and bookkeeping checks only.'}


def _require(ok, message):
    if not ok:
        raise ValueError(message)


def _saved(name):
    return json.loads((ROOT/'results'/f'{name}.json').read_bytes())


def _vectors(x, *signals):
    arrays = [np.asarray(a, dtype=float) for a in (x, *signals)]
    _require(arrays[0].ndim == 1 and len(arrays[0]) and np.all(np.diff(arrays[0]) > 0.),
             'expected strictly increasing, nonempty native energies')
    _require(all(a.shape == arrays[0].shape and np.all(np.isfinite(a)) and np.all(a > 0.)
                 for a in arrays), 'missing, mismatched or invalid channels')
    return arrays


def closure(candidate, target, transmission):
    """All three log ratios on unchanged target energies; no fitted normalizations."""
    base, i0, i1, i2 = _vectors(*candidate)
    x, upstream, observed, t = _vectors(*target, transmission)
    _require(x[0] >= base[0] and x[-1] <= base[-1] and np.all(t <= 1.),
             'extrapolation or invalid transmission')
    u = np.interp(x, base, i1/i0)
    b = np.interp(x, base, i2/i1)
    ratio = observed/upstream
    c = np.log(b*u/ratio)
    m = np.log((upstream*b*t)/observed)
    p = np.log(t/u)
    direct = np.log(np.interp(x, base, i2/i0)/ratio)
    _require(np.isfinite([c, m, p, direct]).all(), 'nonfinite contrasts')
    return {'C': c, 'M': m, 'P': p, 'C_direct': direct}


def _stats(signal):
    return {'mean': float(signal.mean()), 'min': float(signal.min()),
            'max': float(signal.max()), 'span': float(np.ptp(signal))}


def summarize(values):
    m = values['M']
    err = np.expm1(m)
    out = {k: _stats(values[k]) for k in LOGS}
    out.update(rows=len(m), MARE=float(np.mean(np.abs(err))), signed=float(err.mean()),
               max_identity_error=float(np.max(abs(m-values['C']-values['P']))),
               max_interpolation_change=float(np.max(abs(values['C']-values['C_direct']))),
               lower_bound_P=max(0., out['M']['span']-out['C']['span']))
    return out


def _near(values, x, edge, threshold):
    below, gap, above = (x < threshold, (x >= threshold) & (x < edge), x >= edge)
    before = (x >= edge-45) & (x < edge-25)
    after = (x >= edge+20) & (x < edge+40)
    _require(all(mask.any() for mask in (below, gap, above, before, after)), 'empty contrast')
    return {
        'bands': {key: summarize({k: v[mask] for k, v in values.items()})
                  for key, mask in zip(BANDS, (below, gap, above), strict=True)},
        'step': {k: float(values[k][after].mean()-values[k][before].mean()) for k in LOGS},
        'step_rows': [int(before.sum()), int(after.sum())],
    }


def _reference(symbol):
    if symbol == 'Nb':
        original = _saved('spinor')
        hashes = {'3920': original['blank_sha256'], **original['source_sha256']}
        scores = {key: {w: row['ionized_all'] for w, row in entries.items()}
                  for key, entries in original['rows'].items()}
        return hashes, original['K_charged_eV'], scores
    reveal = _saved('zr-reveal')
    zr_evidence.verify(_saved('zr-prediction'), reveal)
    return reveal['archived_file_sha256'], reveal['physics']['delta_scf_eV'], {'3951': reveal['windows']}


def _summarize_case(symbol, candidate, targets, transmission, hashes, threshold):
    targets_summary, traces = {}, {}
    for key, (x, upstream, observed) in targets.items():
        _vectors(x, upstream, observed)
        masks = niobium.select(x) if symbol == 'Nb' else zr.select(x)
        windows, series = {}, {}
        for name, mask in masks.items():
            energy = x[mask]
            grid, t = transmission[name]
            positions = np.searchsorted(grid, energy)
            _require(np.all(positions < len(grid)) and np.array_equal(grid[positions], energy),
                     'changed model abscissas')
            values = closure(candidate, (energy, upstream[mask], observed[mask]), t[positions])
            row = summarize(values)
            if name == 'near_edge':
                row.update(_near(values, energy, EDGE[symbol], threshold))
            windows[name] = row
            series[name] = dict(row_index=np.flatnonzero(mask).tolist(), energy_eV=energy.tolist(),
                                **{k: v.tolist() for k, v in values.items()})
        targets_summary[str(key)] = windows
        traces[str(key)] = series
    return {'source_sha256': hashes, 'candidate': KEYS[symbol][0], 'edge_eV': EDGE[symbol],
            'threshold_eV': threshold, 'targets': targets_summary}, traces


def _nb(root):
    folder = root/'源数据/日本/nims_mdr_xdi'
    candidate_id, *ids = KEYS['Nb']
    header, candidate = foil.read(folder, candidate_id)
    targets, hashes = {}, {str(candidate_id): header['sha256_data']}
    for key in ids:
        h, (e, _, i1, i2) = foil.read(folder, key)
        foil.transfer_guard(header, h)
        hashes[str(key)] = h['sha256_data']
        targets[key] = e, i1, i2
    _require(hashes == _reference('Nb')[0], 'unrecognized Nb scans')
    levels = _saved('rel_atom')['cases']['Nb']['extrapolated']
    a = rel_atom.solve(41, intervals=2400)
    sections = {}
    with spinor.build_kernel() as lib:
        curve, _ = spinor_check.background(lib, a)
        for name in ('near_edge', 'anchor_window'):
            x = np.unique(np.concatenate([e[niobium.select(e)[name]] for e, _, _ in targets.values()]))
            sigma = spinor_check.model(lib, a, curve, levels, x, name == 'near_edge')['ionized_all']
            sections[name] = x, niobium.nb_transmission(sigma)
    return _summarize_case('Nb', candidate, targets, sections, hashes, levels['delta_scf_eV'])


def _zr(root):
    # Post-reveal diagnostic only. The original two-stage code is unchanged.
    d = zr._inputs(root)
    zr._validate(d)
    raw = zr._check(zr._data_path(root, 3950).read_bytes(), zr.RECORDS[3950].file)
    i0 = np.loadtxt(BytesIO(raw), skiprows=14, usecols=(3,), comments=None, ndmin=1)
    observed = zr._open_target(root)
    hashes = {str(k): zr.RECORDS[k].file for k in KEYS['Zr']}
    _require(hashes == _reference('Zr')[0], 'unrecognized Zr scans')
    candidate = d.blank_energy, i0, d.blank_i1, d.blank_i2
    targets = {3951: (d.energy, d.i1, observed)}
    x = {name: d.energy[mask] for name, mask in zr.select(d.energy).items()}
    sections, physics = zr._cross_sections(x)
    transmission = {name: (grid, zr.transmission(sections[name])) for name, grid in x.items()}
    return _summarize_case('Zr', candidate, targets, transmission, hashes, physics['delta_scf_eV'])


def _finite(x):
    return type(x) in (float, int) and math.isfinite(x)


def _equal(x, y):
    return _finite(x) and math.isclose(x, y, abs_tol=1.e-11, rel_tol=1.e-10)


def _check_stats(row):
    n = row['rows']
    _require(type(n) is int and n > 0, 'empty or invalid row count')
    for k in LOGS:
        v = row[k]
        _require(set(v) == {'min', 'max', 'mean', 'span'} and all(_finite(a) for a in v.values())
                 and v['min']-1.e-12 <= v['mean'] <= v['max']+1.e-12
                 and _equal(v['span'], v['max']-v['min']) and v['span'] >= 0., 'invalid extrema')
    m, c, p = [row[k] for k in ('M', 'C', 'P')]
    _require(_equal(m['mean'], c['mean']+p['mean'])
             and _equal(row['lower_bound_P'], max(0., m['span']-c['span']))
             and abs(c['span']-p['span']) <= m['span']+1.e-11
             and m['span'] <= c['span']+p['span']+1.e-11, 'inconsistent path contrast')
    _require(all(_finite(row[k]) for k in ('max_identity_error', 'max_interpolation_change',
                                           'signed', 'MARE'))
             and 0. <= row['max_identity_error'] < 1.e-11 and row['max_interpolation_change'] >= 0.
             and row['signed'] > -1 and abs(row['signed']) <= row['MARE']+1.e-12
             and m['mean']-1.e-11 <= math.log1p(row['signed']) <= m['max']+1.e-11,
             'inconsistent error summaries')


def _check_near(row):
    bands = row['bands']
    _require(set(bands) == set(BANDS), 'missing bands')
    for band in bands.values():
        _check_stats(band)
    _require(sum(b['rows'] for b in bands.values()) == row['rows'], 'missing native points')
    for name in LOGS:
        means = sum(b['rows']*b[name]['mean'] for b in bands.values())/row['rows']
        _require(_equal(means, row[name]['mean'])
                 and _equal(min(b[name]['min'] for b in bands.values()), row[name]['min'])
                 and _equal(max(b[name]['max'] for b in bands.values()), row[name]['max']),
                 'subwindow summaries disagree')
    for k in ('MARE', 'signed'):
        _require(_equal(sum(b['rows']*b[k] for b in bands.values())/row['rows'], row[k]),
                 'subwindow score drift')
    for k in ('max_identity_error', 'max_interpolation_change'):
        _require(_equal(max(b[k] for b in bands.values()), row[k]), 'band maximum mismatch')
    step = row['step']
    _require(set(step) == set(LOGS) and all(_finite(step[k]) and abs(step[k]) <= row[k]['span']+1.e-11
                                             for k in LOGS)
             and _equal(step['M'], step['C']+step['P']) and len(row['step_rows']) == 2
             and all(type(x) is int and 0 < x < row['rows'] for x in row['step_rows']),
             'invalid before/after contrast')


def verify(report):
    """Verify public arithmetic, source links and agreement with original summaries."""
    _require(set(report) == {*SCHEMA, 'cases'} and all(type(report[k]) is type(v) and report[k] == v
             for k, v in SCHEMA.items())
             and set(report['cases']) == set(KEYS), 'changed scope or acceptance')
    for symbol, ids in KEYS.items():
        case = report['cases'][symbol]
        hashes, threshold, scores = _reference(symbol)
        _require(case['source_sha256'] == hashes and set(hashes) == set(map(str, ids))
                 and case['candidate'] == ids[0] and case['edge_eV'] == EDGE[symbol]
                 and math.isclose(case['threshold_eV'], threshold, abs_tol=1.e-7, rel_tol=0.)
                 and set(case['targets']) == set(map(str, ids[1:])) == set(scores),
                 'changed scans, edge or K threshold')
        for key, windows in case['targets'].items():
            _require(set(windows) == set(scores[key]), 'window mismatch')
            for name, row in windows.items():
                _check_stats(row)
                if name == 'near_edge':
                    _check_near(row)
                src = scores[key][name]
                _require(row['rows'] == src['rows']
                         and abs(row['MARE']-src['mean_absolute_relative_error']) < 1.e-7
                         and abs(row['signed']-src['signed_mean_relative_error']) < 1.e-7,
                         'original point count or score changed')
    return True


def run(root, *, local_points=None):
    """Recompute from only the seven listed files, no access to any other scans."""
    root = Path(root)
    cases, traces = {}, {}
    for symbol, compute in [('Nb', _nb), ('Zr', _zr)]:
        cases[symbol], traces[symbol] = compute(root)
    result = dict(SCHEMA, cases=cases)
    verify(result)
    if local_points is not None:
        out = Path(local_points)
        _require(out.parent.is_dir() and not out.resolve().is_relative_to(ROOT.parent)
                 and not out.exists() and not out.is_symlink(), 'private path outside repository only')
        with out.open('x', encoding='utf-8') as stream:
            json.dump(traces, stream, allow_nan=False, separators=(',', ':'))
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--atlas-root', type=Path, required=True)
    parser.add_argument('--local-points', type=Path)
    args = parser.parse_args()
    print(json.dumps(run(args.atlas_root, local_points=args.local_points), indent=2, allow_nan=False))
