"""Replay a chronological reference-arm transfer on a pinned public BMM collection."""
import argparse
import json
from pathlib import Path
from hashlib import sha256
import io
import numpy as np
from src.currents import Calibration, evaluate

ROOT = Path(__file__).resolve().parents[1]
FOLDER = Path('outputs/high_confidence_pairs/external_assets_v08/bmm_standards_source')
VERSION = '7f5728eb2b59d98305e41a908d0791b0baeab869'
LABELS = ['energy eV','requested_energy eV','measurement_time seconds','xmu','I0 nA','It nA','Ir nA']


def scan(path):
    raw = path.read_bytes()
    text = raw.decode('utf-8-sig')
    h = {k[1:].strip():v.strip() for k,v in (s.split(':',1) for s in text.splitlines()
         if s.startswith('#') and ':' in s)}
    if (h.get('Element.reference_material')!='Fe foil' or h.get('Element.edge')!='K'
            or h.get('Element.symbol')!='Fe'):
        raise ValueError('missing Fe K foil identity')
    if [h.get(f'Column.{i+1}') for i in range(7)]!=LABELS:
        raise ValueError('channel units or names')
    detector = [h[k] for k in ('Facility.name','Beamline.name','Mono.name','Detector.I1','Detector.I2')]
    x, command, seconds, _, i0, it, ir = np.loadtxt(io.StringIO(text),usecols=range(7)).T
    if (not np.isfinite([x,command,it,ir,seconds]).all()
            or np.any(it<=0) or np.any(ir<=0) or np.any(seconds<=0)):
        raise ValueError('invalid current or dwell')
    if np.any(np.diff(x)<=0) or np.any(np.diff(command)<=0):
        raise ValueError('energy order')
    mask = (x>=7082)&(x<=7182)
    if x[0]>7082 or x[-1]<7182 or mask.sum()<20:
        raise ValueError('limited coverage')
    key = sha256(np.asarray([x,i0,it,ir],dtype='<f8').tobytes()).hexdigest()
    return dict(file=path.name, uid=h['Scan.uid'], at=h['Scan.start_time'], sha256=sha256(raw).hexdigest(),
                fingerprint=key, detector=detector, mode=h.get("Scan.plot_hint","").split("  --")[0], x=x, cmd=command, it=it, ir=ir, mask=mask)


def public(s):
    return {k:s[k] for k in ('file','uid','at','sha256','fingerprint','mode')}


def compute(directory, local=None):
    skipped, cohort, rows = [], [], []
    files = sorted(directory.glob('*.xdi'))
    if len(files)!=38:
        raise ValueError('expected all 38 files in the pinned Fe directory')
    for path in files:
        try:
            cohort.append(scan(path))
        except ValueError as e:
            skipped.append(dict(file=path.name,reason=str(e)))
    if len(cohort)<2:
        raise ValueError('no validation scans')
    cohort.sort(key=lambda s:s['at'])
    start = cohort[0]
    cal = Calibration.fit(start['uid'],start['x'],start['it'],start['ir'])
    cmd = Calibration.fit(start['uid'],start['cmd'],start['it'],start['ir'])
    mean = float(cal.ratio[start['mask']].mean())
    known = set((cal.uid,start['fingerprint']))
    points = {}
    for s in cohort[1:]:
        uid = s['uid']
        if (s['detector']!=start['detector'] or uid in known or s['fingerprint'] in known
                or s['at']<=start['at']):
            skipped.append(dict(file=s['file'],reason='different instrument, duplicate or tied time'))
            continue
        known.update([uid,s['fingerprint']])
        x, request, it, ir = [s[k][s['mask']] for k in ('x','cmd','it','ir')]
        y = cal.predict(uid,x,it)
        control = cmd.predict(uid,request,it)
        rows.append(dict(**public(s),n=len(x), observed_axis=evaluate(y,ir),
                         pre_ratio=float(np.median((y/ir)[x<7102.])),
                         post_ratio=float(np.median((y/ir)[x>7132.])),
                         requested_axis=evaluate(control,ir), flat=evaluate(it*mean,ir)))
        points[uid] = dict(energy_eV=x.tolist(),target_nA=ir.tolist(),estimate_nA=y.tolist(),
                           incident_nA=it.tolist(),command_eV=request.tolist())
    if local:
        local.write_text(json.dumps(points,allow_nan=False))
    out = dict(schema='xas-reference-arm/1', kind='retrospective-transfer',
               source='https://github.com/NSLS2/bmm-standards/tree/'+VERSION+'/Data/Fe',
               target='Ir', input='It', sample_prediction=False, calibration=public(start),
               settings=start['detector'], records=len(files), skipped=skipped, rows=rows)
    out['summary'] = summarize(out)
    return out


def summarize(out):
    rows = out['rows']
    all_rows = rows+[out['calibration']]
    if (not rows or len(all_rows)+len(out['skipped'])!=out['records']
            or len({r['uid'] for r in all_rows})!=len(all_rows)
            or len({r['fingerprint'] for r in all_rows})!=len(all_rows)
            or any(r['at']<=out['calibration']['at'] or r['n']<20 for r in rows)
            or out['sample_prediction'] or out['target']!='Ir'):
        raise ValueError('invalid cohort or scope')
    def summary(group):
        d = [r['observed_axis']['relative_l1'] for r in group]
        return dict(scans=len(d),points=sum(r['n'] for r in group),
                    median=float(np.median(d)), worst=max(d),
                    median_log_mae=float(np.median([r['observed_axis']['log_mae'] for r in group])),
                    median_mae_nA=float(np.median([r['observed_axis']['mae_nA'] for r in group])),
                    below_1pct=sum(v<=.01 for v in d),
                    median_requested=float(np.median([r['requested_axis']['relative_l1'] for r in group])),
                    median_flat=float(np.median([r['flat']['relative_l1'] for r in group])))
    return dict(all=summary(rows), dates={date:summary([r for r in rows if r['at'][:10]==date])
                                      for date in sorted({r['at'][:10] for r in rows})})


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--atlas-root',type=Path)
    p.add_argument('--fe-directory',type=Path)
    p.add_argument('--output',type=Path)
    p.add_argument('--local-points',type=Path,help='Private per-point rendering input, outside Git')
    args=p.parse_args()
    if not (args.atlas_root or args.fe_directory):
        p.error('provide --atlas-root or --fe-directory')
    directory = args.fe_directory or args.atlas_root/FOLDER/('NSLS2-bmm-standards-'+VERSION[:7])/'Data/Fe'
    result=compute(directory,args.local_points)
    text=json.dumps(result,indent=2,allow_nan=False)+'\n'
    if args.output:
        args.output.write_text(text)
    print(json.dumps(result['summary'],indent=2))
