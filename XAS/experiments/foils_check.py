"""Read a fixed public NIMS 9809 development set. Print aggregate diagnostics only."""
import argparse
from datetime import datetime
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import re

import numpy as np


# Public identifiers only. Never discover files by searching through other datasets.
RECORDS = {
    3903: 'e743a0e4-46eb-4373-a3e1-822f3df9d477',
    3932: 'b22ed6f1-2cc3-4a23-ae74-76b3d20b08f1',
    3899: 'badc8b57-7fdf-4023-9007-d6a29f7c8667',
    3920: '0a414f6b-35f1-48b8-ae59-5087d394ed4c',
    3921: '345c917f-a5ba-4672-9ccf-d60dd1d0ca19',
    3918: 'a478a4be-0881-41fa-9ac7-fc2284d6625b',
    3922: '312754cb-c267-4494-9166-9d4b4aab4713',
    3919: 'bee99601-cce1-4c67-80fd-8d485cf61234',
    3609: '9f6042b2-05e3-4274-9132-360764e401b1',
    3610: '40f58f6d-0dd0-461c-b07b-bb900c3b9e2f',
    3616: '4890c804-8d02-43a4-ba13-3bdbeebc104a',
    3617: 'af3d80a9-4673-4639-9174-090ad8bd1b19',
}
MAIN = {3903: ('Fe', 5.), 3932: ('Ti', 3.), 3899: ('Cu', 6.), 3920: ('Nb', 12.7)}
REFERENCE = {3921: 'NbO', 3918: 'Nb2O3', 3922: 'NbO2', 3919: 'Nb2O5'}
PF = {3609: 149, 3610: 150, 3616: 146, 3617: 147}
NIST = 'https://physics.nist.gov/PhysRefData/XrayMassCoef/'
# Z, nominal g/cm³, lower, K threshold and upper energies (eV), mass attenuation
# (cm²/g) at lower, threshold below/above, and upper. Ti also has a 5 keV knot.
TABLE = {
    'Fe': (26, 7.874, [6000., 7112., 8000.], [84.84, 53.19, 407.6, 305.6]),
    'Ti': (22, 4.540, [4000., 4966.4, 5000., 6000.], [151.7, 83.80, 687.8, 683.8, 432.3]),
    'Cu': (29, 8.960, [8000., 8978.9, 10000.], [52.55, 38.29, 278.4, 215.9]),
    'Nb': (41, 8.570, [15000., 18985.6, 20000.], [26.72, 14.09, 87.84, 77.12]),
}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def bragg(deg, spacing_A):
    require(np.all((deg > 0) & (deg < 90)) and spacing_A > 0, 'invalid observed angle or spacing')
    return 12398.41984332 / (2 * spacing_A * np.sin(np.deg2rad(deg)))


def counts(columns, values):
    """Only applies to the Aichi records. No second offset subtraction."""
    expected = [('I0', 'I0'), ('I1', 'I1'), ('I2(Ref)', 'I2')]
    require(len(columns) == 3 and values.ndim == 2 and values.shape[1] == 3, 'column count')
    for c, (name, detector) in zip(columns, expected, strict=True):
        require(c['name'] == name and c['reference_to_detector'] == detector
                and c['unit'] == 'count' and c['type'] == 'processed'
                and c['detection'] == 'transmission'
                and c['additional_data'] == 'Offset subtracted', 'unknown Aichi channel')
    require(np.isfinite(values).all() and (values > 0).all(), 'invalid counts')
    return values


def attenuation(element, energy, um):
    """Nominal normal-incidence transmission. No interpolation across the edge."""
    _, rho, x, y = TABLE[element]
    require(np.isfinite(um) and um > 0, 'invalid path length')
    require(np.all((energy >= x[0]) & (energy <= x[-1])), 'NIST table range')
    lower = np.interp(np.log(energy), np.log(x[:2]), np.log(y[:2]))
    upper = np.interp(np.log(energy), np.log(x[1:]), np.log(y[2:]))
    return np.exp(-np.exp(np.where(energy < x[1], lower, upper)) * rho * um * 1e-4)


def transfer_guard(anchor, target):
    """Consistency checks, not proof of a blank or matched detector sensitivity."""
    elapsed = (datetime.fromisoformat(target['time']) -
               datetime.fromisoformat(anchor['time'])).total_seconds()
    require(anchor['sample'] == 'Nb' and anchor['sample_um'] == 12.7
            and anchor['reference'] is None and anchor['reference_um'] is None
            and target['reference'] == 'Nb' and target['reference_um'] == 12.7
            and target['sample'] in REFERENCE.values(), 'reference identity')
    require(0 < elapsed <= 20*60 and anchor['beamline'] == 'BL5S1'
            and all(anchor[k] == target[k] for k in
                    ('beamline','spacing_A','dwell_s','offset_header','electronics')),
            'different session or detector settings')


def predict_ref(blank_e, blank_i1, blank_i2, target_e, target_i1, transmission):
    """Condition only on a candidate blank, target upstream counts and theory."""
    for e, x, y in [(blank_e, blank_i1, blank_i2), (target_e, target_i1, transmission)]:
        require(e.ndim == 1 and e.size > 0 and x.shape == y.shape == e.shape
                and (np.diff(e) > 0).all() and np.isfinite([e,x,y]).all()
                and (x > 0).all() and (y > 0).all(), 'grid or channel mismatch')
    require(target_e[0] >= blank_e[0] and target_e[-1] <= blank_e[-1]
            and (transmission <= 1).all(), 'invalid transmission or extrapolation')
    return target_i1 * np.interp(target_e, blank_e, blank_i2 / blank_i1) * transmission


def double_ratio(i2, i1, blank_ratio):
    return (i2 / i1) / blank_ratio


def jump(e, signal, edge):
    def band(low, high):
        v = signal[(e > edge + low) & (e < edge + high)]
        require(v.size and np.isfinite(v).all(), 'missing band')
        return float(v.mean())
    return band(40, 90) - band(-90, -40)


def thickness(item):
    shape = item['shape']
    if shape['type'] != 'foil':
        return None
    size = shape['size']
    require(size['unit'] == 'μm' and size['type'] == 'thickness'
            and size['value'] > 0, 'foil dimensions')
    return float(size['value'])


def read(root, key):
    path = root / RECORDS[key]
    raw, meta, api = [(path / name).read_bytes()
                      for name in ('spectrum_source.dat','metadata.json','source_api.json')]
    record, md = json.loads(api)['data'], json.loads(meta)
    url = f'https://doi.org/10.48505/nims.{key}'
    require(record['id'] == RECORDS[key] and record['attributes']['doi'] == url
            and record['attributes']['visibility'] == 'open_to_public'
            and record['attributes']['state'] == 'published', 'not the pinned public record')
    lines = raw.decode('utf-8-sig').splitlines()
    signature, facility, beamline = lines[0].split()
    n = next(i for i, line in enumerate(lines) if line.strip().startswith('Offset'))+1
    spacing = float(re.search(r'D=\s*([\d.]+)', lines[4]).group(1))
    data = np.loadtxt(StringIO('\n'.join(lines[n:])))
    pf = key in PF
    require(signature == '9809' and 'Transmission' in lines[5]
            and re.search(r'Si\(111\)', lines[4]) and data.ndim == 2
            and data.shape == (int(lines[5].split('Points=')[1]), 5 if pf else 6)
            and np.isfinite(data).all() and (data > 0).all(), '9809 layout')
    require(lines[n-3].split()[:3] == ['Angle(c)','Angle(o)','time/s']
            and lines[n-2].split()[1:] == (['0','0','1','2'] if pf else ['0','0','1','2','2']),
            'unexpected measurement mode')
    e = bragg(data[:,1], spacing)
    offset = [float(v) for v in lines[n-1].split()[3:]]
    require((np.diff(e) > 0).all() and len(offset) == data.shape[1]-3
            and (data[:,2] == data[0,2]).all(), 'energy, header offset or dwell')
    info = md['data_info']
    report = dict(doi=url, mdr=record['id'], pid=info['identifier']['pid'],
                  license=info['license'], beamline=beamline, spacing_A=spacing,
                  rows=len(e), dwell_s=float(data[0,2]), offset_header=offset,
                  sha256_data=sha256(raw).hexdigest(), sha256_metadata=sha256(meta).hexdigest(),
                  sha256_record=sha256(api).hexdigest())
    me = md['measurement']
    if pf:
        require(facility == 'KEK-PF' and beamline == info['class_name'].replace('-', '')
                and md['instrument']['monochrometor']['distance'] == spacing
                and me['method']['detection'] == 'Transmission'
                and me['method']['absorption_edge'] == 'Cu K'
                and md['sample'][0]['chemical_formula'] == 'Cu'
                and all(md['instrument']['xafs'][name]['element'][0]['type']
                        == 'Ionization Chamber' for name in ('I0','I1')), 'PF Cu record')
        six = key in (3610, 3617)
        require(('foil 6 um' if six else 'foil') == md['sample'][0]['additional_data']
                and ('6 um' if six else 'Welter') in lines[2], 'PF specimen')
        report.update(time=me['date']['start_time'], sample='Cu', sample_um=6. if six else None,
                      label=lines[2].strip(), channel_unit=None, offset_subtracted=None,
                      energy_calibration=None,
                      original=f'https://pfxafs.kek.jp/xafsdata/view.php?id={PF[key]}')
        return report, (e, *data[:,3:].T)

    spec = md['files'][0]
    require(facility == 'AichiSR' and beamline == 'BL5S1' and spec['format'] == 9809
            and spec['headerlines'] == n and me['section']['data_points'] == len(e)
            and md['instrument']['monochromator']['detail']['crystal_d'] == spacing
            and [col['name'] for col in spec['columns'][:3]] == ['deg','obs_deg','dwell']
            and [col['unit'] for col in spec['columns'][:3]] == ['deg','deg','sec']
            and spec['columns'][1]['additional_data'] == 'Uncalibrated', 'Aichi schema')
    sample = md['sample']
    foil = MAIN.get(key, ('Nb', None))[0]
    require(me['edges'] == [{'element':foil,'edge':'K'}] and
            sample['chemical_formula'] == (foil if key in MAIN else REFERENCE[key])
            and thickness(sample) == MAIN.get(key, (None,None))[1], 'sample identity')
    reference = md['reference']
    report.update(time=me['measured_time']['start_time'], sample=sample['chemical_formula'],
                  sample_um=thickness(sample), reference=reference['chemical_formula'],
                  reference_um=thickness(reference), channel_unit='count', offset_subtracted=True,
                  temperature=sample['condition']['temperature'],
                  energy_calibration=me['energy_calibration'], angle_state='Uncalibrated',
                  electronics=sha256(json.dumps(me['detectors'],sort_keys=True).encode()).hexdigest())
    return report, (e, *counts(spec['columns'][3:], data[:,3:]).T)


def main_arm(readings, element, um):
    e, i0, i1, _ = readings
    z, rho, x, y = TABLE[element]
    anchor = x[-1]
    band = np.abs(e - anchor) <= 1.
    require(band.any(), 'missing NIST anchor')
    t0 = float(attenuation(element, np.array([anchor]), um)[0])
    ratio = i1 / i0
    return dict(atomic_number=z, nist=NIST+f'ElemTab/z{z}.html', density_g_cm3=rho,
                anchor_eV=anchor, mass_attenuation_cm2_g=y[-1], rows=int(band.sum()),
                nominal_T=t0, observed_mean_I1_over_I0=float(ratio[band].mean()),
                observed_I0_mean=float(i0[band].mean()), observed_I1_mean=float(i1[band].mean()),
                maximum_I1_over_I0=float(ratio.max()),
                log_jump=jump(e, -np.log(ratio), x[1]), predicted_I1=None,
                reason='No measured blank I1/I0 response on the main arm.')


def errors(est, obs):
    delta = est/obs - 1
    return dict(rows=len(obs), observed_I2_mean=float(obs.mean()),
                predicted_I2_mean=float(est.mean()),
                signed_mean_relative_error=float(delta.mean()),
                mean_absolute_relative_error=float(np.abs(delta).mean()),
                mean_absolute_error_counts=float(np.abs(est-obs).mean()))


def nb_arm(blank, target, um):
    eb, _, b1, b2 = blank
    e, _, i1, i2 = target
    edge, anchor = TABLE['Nb'][2][1:]
    anchor_t = float(attenuation('Nb', np.array([anchor]), um)[0])

    def window(mask, use_anchor=False):
        grid = e[mask]
        t = np.full(grid.shape, anchor_t) if use_anchor else attenuation('Nb', grid, um)
        est = predict_ref(eb, b1, b2, grid, i1[mask], t)
        result = errors(est, i2[mask])
        ratio = np.interp(grid, eb, b2/b1)
        result.update(observed_mean_double_ratio=float(double_ratio(i2[mask], i1[mask], ratio).mean()),
                      nominal_T_mean=float(t.mean()),
                      no_foil_mean_absolute_relative_error=errors(i1[mask]*ratio, i2[mask])[
                          'mean_absolute_relative_error'])
        return result

    return dict(anchor_window=window(np.abs(e-anchor) <= 1., True),
                pre_edge=window((e >= edge-200) & (e < edge-50)),
                near_edge=window((e >= edge-50) & (e < edge+100)),
                post_edge=window((e >= edge+100) & (e <= edge+900)),
                log_jump=jump(e, np.log(i1/i2), edge))


def compute(atlas_root):
    root = Path(atlas_root)/'源数据'/'日本'/'nims_mdr_xdi'
    records, signals = {}, {}
    for key in RECORDS:
        records[key], signals[key] = read(root, key)
    require(len({v['sha256_data'] for v in records.values()}) == len(records), 'duplicate file')

    main = {str(key): main_arm(signals[key], *MAIN[key]) for key in MAIN}
    nb = {}
    for key in REFERENCE:
        transfer_guard(records[3920], records[key])
        nb[str(key)] = nb_arm(signals[3920], signals[key], records[key]['reference_um'])
    eb, _, b1, b2 = signals[3920]
    cu = {}
    for key in PF:
        e, i0, i1 = signals[key]
        cu[str(key)] = jump(e, np.log(i0/i1), 8979.)
    return {
        'scope': 'Public development data. Nominal NIST transmission and conditional Nb reference counts.',
        'sample_counts_validated': False, 'independent_blind_test': False,
        'new_first_principles_prediction': False,
        'nist_density': NIST+'tab1.html',
        'records': {str(k):v for k,v in records.items()},
        'windows_eV': dict(anchor_half_width=1., jump=[[-90,-40],[40,90]],
                           Nb_K=18985.6, Nb_bands=[[-200,-50],[-50,100],[100,900]],
                           PF_Cu_K=8979.),
        'main_arm': main,
        'nb_control': dict(candidate='3920', verified_empty=False,
                           detector_response_verified=False, geometry_verified=False,
                           log_jump=jump(eb, np.log(b1/b2), TABLE['Nb'][2][1]),
                           assumption='No reference foil in 3920, stable I2/I1 response, normal incidence.',
                           interpolation='Log-log interpolation of NIST total mass attenuation on each side of K.'),
        'nb_reference': nb,
        'pf_copper': dict(log_jump=cu, PF6_jump_BL9C_over_BL9A=cu['3617']/cu['3610'],
                          proof_of_identity=False, offset_treatment='Values as stored. State unknown.'),
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--atlas-root', type=Path, required=True)
    print(json.dumps(compute(parser.parse_args().atlas_root), indent=2, ensure_ascii=False,
                     allow_nan=False))
