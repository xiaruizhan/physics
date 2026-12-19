"""Re-score portable derived curves. --run-dir and --atlas-root re-import local evidence."""
import argparse
from hashlib import sha256
import io
import json
from pathlib import Path
import re
import sqlite3
import numpy as np
from src.energy import (require, preedge, axes, axis_set, AXES, GRID, compare_replicas,
                        on_grid, assess, summarize)

ROOT = Path(__file__).resolve().parents[1]
CALC = ROOT.parent/'calculation'
FIXTURE = ROOT/'fixtures'/'energy.json'
REF = CALC/'reference'/'xas-k.json'
RECORDS = [CALC/'submissions'/f'M{i:02}.json' for i in range(1,9)]
SHA = '0baaaf007e6dbab037502a87323899fbb26ee147b5ea766fb4593e9097ca30cf'


def load(path):
    return json.loads(path.read_text(encoding='utf-8'))


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def encode(data):
    return json.dumps(data, ensure_ascii=False, allow_nan=False, indent=2)+'\n'


def read_scan(db, root, formula, system, scan, mp):
    name = 'canada:'+system['element']+'_id'+scan['id']
    [(detail, material, sample)] = db.execute(
        "SELECT detail, material, formula FROM pairs WHERE id=? AND edge='K'", (name,))
    info = json.loads(detail)
    require(info['split'] == 'train' and mp == material and sample == formula, 'sample identity')
    path = root/info['record_dir']/'experiment.xdi'
    text = path.read_text(encoding='utf-8-sig')
    h = {k[1:].strip().lower():v.strip() for k,v in
         (line.split(':',1) for line in text.splitlines() if line.startswith('#') and ':' in line)}
    require(h['element.symbol'] == system['element'] and h['element.edge'] == 'K'
            and float(h['element.edge_energy'].split()[0]) == system['edge']
            and h['sample.id']==scan['id'] and h['sample.formula']==formula
            and h['facility.name'] == scan['station']
            and h['beamline.scan_mode'].lower() == 'transmission', 'XDI mismatch')
    a = np.loadtxt(io.StringIO(text)).T
    labels = [h[f'column.{i+1}'].split()[0].lower() for i in range(len(a))]
    require(len(set(labels)) == len(labels) and labels[:2] == ['energy','mu'] and h['column.1'].endswith('eV'), 'XDI units')
    columns = dict(zip(labels, a, strict=True))
    energy = a[0]-system['edge']
    require(energy[-1] >= 90, 'missing post edge')
    y = preedge(energy, a[1])
    diff = float(np.max(abs(y-scan['mu'])))
    require(diff < 1e-7, 'cannot reconstruct stored reference')
    channel = None
    if {'i0','itrans'}.issubset(labels):
        i0, it = columns['i0'], columns['itrans']
        require(np.all(i0>0) and np.all(it>0), 'invalid transmission')
        optical = np.log(i0/it)
        alt = preedge(energy, optical)
        channel = dict(raw_mae=float(np.mean(abs(optical-a[1]))),
                       normalized_mae=float(np.mean(abs(alt-y))),
                       max_abs=float(np.max(abs(alt-y))), normalized=alt.tolist())
    return dict(sha256=digest(path), columns=labels, rows=len(energy),
                xdi_declares_fe_foil=h.get('sample.reference','').lower() == 'fe foil',
                stored_max_abs=diff, transmission=channel)


def geometry(base, frozen, root, formula):
    structure = root/frozen['source']
    require(digest(structure) == frozen['sha256'], 'structure changed')
    at = base.split('\nATOMS\n')[1].splitlines()
    sites = [l.split() for l in at if len(l.split())==7 and l.strip()[0] in '-+0123456789']
    xyz = np.array([[float(x) for x in s[:3]] for s in sites])
    radii = np.linalg.norm(xyz,axis=1)
    require(np.allclose(radii, [float(s[5]) for s in sites], atol=1e-4)
            and radii[0] == 0 and len(set(map(tuple,xyz))) == len(sites), 'inconsistent geometry')
    a = load(REF)['systems'][formula]['lattice']
    n, distance, element = (6, a/2, 'O') if formula=='FeO' else (12, a/np.sqrt(2), 'Pd')
    shell = np.where(abs(radii-radii[1:].min())<1e-4)[0]
    require(len(shell)==n and all(sites[i][4]==element for i in shell)
            and abs(radii[shell[0]]-distance)<1e-4, 'first shell')
    count = lambda r: {k:sum(s[4]==k and float(s[5]) <= r for s in sites)
                       for k in sorted(set(s[4] for s in sites))}
    return dict(cif_sha256=frozen['sha256'], cluster=count(np.inf), within_4A=count(4),
                nearest=dict(species=element, count=n, distance_A=float(np.mean(radii[shell]))))


def project(d, edge):
    w, mu, mu0 = np.array(d['patch'])
    m = d['axis']
    coords = axis_set(w, edge, m['k0_eV'], m['electron_at_k0_eV'])
    return {**{k:on_grid(x, mu) for k,x in coords.items()},
            **{k+'_atom':on_grid(x,mu0) for k,x in coords.items() if k!='electron'}}


def import_runs(folder, root):
    ref = load(REF)
    snapshot = folder/(SHA+'.json')
    require(digest(snapshot) == ref['origin'] == SHA, 'snapshot')
    original = load(snapshot)
    require(original['n']==3 and not original['failed'], 'batch')
    fixture = dict(reference_sha256=digest(REF), snapshot=SHA, systems={}, methods={})
    db = sqlite3.connect((root/'xas_atlas/.data/catalog.sqlite').resolve().as_uri()+
                         '?mode=ro&immutable=1', uri=True)
    for s,system in ref['systems'].items():
        frozen = original['materials'][s]
        base = (CALC/'engine'/'inputs'/s/'base.inp').read_text()
        fixture['systems'][s] = dict(geometry=geometry(base, frozen, root, s),
            scans={v['id']:read_scan(db,root,s,system,v,frozen['material']) for v in system['scans']})
    db.close()
    for method in original['methods']:
        variant = method['id']
        record = fixture['methods'][variant] = {}
        for name,case in method['cases'].items():
            edge = ref['systems'][name]['edge']
            reps, flags = [], []
            for n,trial in enumerate(case['runs'],1):
                f = folder/variant/str(n)/name
                require(load(f/'record.json') == trial and trial['valid'], 'trial')
                for file,key in [('feff.inp','input'),('xmu.dat','xmu'),('log.txt','log')]:
                    require(digest(f/file)==trial[key], file)
                inp = (f/'feff.inp').read_text().splitlines()
                expect = (CALC/'engine'/'inputs'/name/'base.inp').read_text().splitlines()
                expect = [l.rstrip() for l in expect if not l.startswith('SCF')]
                expect.insert(1,'COREHOLE '+method['hole'])
                if method['scf']:
                    expect.insert(2,'SCF 4.0 0 35 0.2 3')
                require(inp[0].endswith(expect[0][5:]) and [l.rstrip() for l in inp[1:]]==expect[1:], 'input differs')
                raw = (f/'xmu.dat').read_text()
                chem = float(re.search(r'\bMu=\s*([0-9.+E-]+)eV',raw)[1])
                a = np.loadtxt(io.StringIO(raw))
                meta, xs = axes(a, chem, edge)
                # Minimal shared interpolation stencil. Store relative amplitudes only.
                lo = min(np.searchsorted(x,GRID[0])-1 for x in xs.values())
                hi = max(np.searchsorted(x,GRID[-1])+1 for x in xs.values())
                b = a[max(lo,0):hi][:,[0,3,4]].T.copy()
                b[1:] /= b[1:].max(axis=1,keepdims=True)
                patch = dict(axis=meta, patch=b.tolist())
                curves = project(patch, edge)
                require(np.max(abs(curves['nominal']-case['y'])) < 1e-7, 'baseline changed')
                if n==1:
                    record[name] = patch
                reps.append(curves)
                flags.append(sorted(set(re.findall(r'IEEE_\w+', ' '.join(trial['messages'])))))
            record[name].update(repeat_max=compare_replicas(reps), flags=flags,
                                xmu_sha256=[t['xmu'] for t in case['runs']])
    return fixture


def compute(fixture=None):
    data = load(FIXTURE) if fixture is None else fixture
    ref = load(REF)
    require(data['snapshot']==SHA==ref['origin'] and data['reference_sha256']==digest(REF)
            and ref['grid']==[10,40,.25], 'reference identity')
    submissions = {r['variant']:r for r in map(load,RECORDS)}
    require(data['methods'].keys()==submissions.keys() and len(submissions)==8, 'cohort')
    out = dict(version='XAS-energy/1', parent=ref['version'], status='development-only',
               calibrated=None, systems={}, methods={})
    for name,sys in ref['systems'].items():
        scans = {v['id']:np.array(v['mu']) for v in sys['scans']}
        source = data['systems'][name]
        require(source['scans'].keys()==scans.keys(), 'scans')
        require(all(np.isfinite(y).all() and abs(np.trapezoid(y,GRID)/30-1)<1e-10
                    for y in scans.values()), 'invalid experimental scale')
        channels = {}
        for key,row in source['scans'].items():
            if row['transmission'] is not None:
                trans = row['transmission']
                err = abs(np.array(trans['normalized'])-scans[key])
                require(abs(err.mean()-trans['normalized_mae'])<1e-7, 'channel mismatch')
                channels[key] = float(err.mean())
        pairwise = [np.mean(abs(a-b)) for i,a in enumerate(scans.values())
                    for b in list(scans.values())[i+1:]]
        out['systems'][name] = dict(flat=assess(np.ones_like(GRID), scans),
            scan_pair_mae=float(np.mean(pairwise)), reconstructed=channels,
            first_shell=source['geometry']['nearest'], nominal_eV=sys['edge'])
        for v,submission in submissions.items():
            d = data['methods'][v][name]
            public = submission['systems'][name]
            require([t['xmu'] for t in public['trials']]==d['xmu_sha256'] and
                    submission['protocol']==ref['version'] and len(d['flags'])==3 and
                    d['repeat_max']<=1e-7, 'trial identity')
            require(abs(d['axis']['offset_eV']+sys['edge']-d['axis']['k0_eV'])<1e-7, 'threshold')
            ys = project(d, sys['edge'])
            require(np.max(abs(ys['nominal']-public['mu'])) < 1e-7, 'legacy parity')
            require(len(public['trials'])==3 and len(set(d['xmu_sha256']))==1, 'repetitions')
            r = out['methods'].setdefault(v,dict(systems={}))
            r['systems'][name] = dict(axis=d['axis'], flagged_runs=sum(map(bool,d['flags'])),
                                       modes={k:assess(y,scans) for k,y in ys.items()})
    out['flat'] = summarize([s['flat'] for s in out['systems'].values()])
    for entry in out['methods'].values():
        entry['balanced'] = {k:summarize([s['modes'][k] for s in entry['systems'].values()])
                             for k in ys}
    return out


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--run-dir', type=Path)
    p.add_argument('--atlas-root', type=Path)
    p.add_argument('--output', type=Path)
    args = p.parse_args()
    if bool(args.run_dir) != bool(args.atlas_root):
        p.error('supply both --run-dir and --atlas-root')
    if args.run_dir:
        f = import_runs(args.run_dir, args.atlas_root)
        result = compute(f)
        FIXTURE.write_text(encode(f))
    else:
        result = compute()
    if args.output:
        args.output.write_text(encode(result))
    else:
        print(encode(result))
