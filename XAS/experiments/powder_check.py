"""Independent TiO2 PXRD position check. Never assign phase from an XAS label."""
import argparse
from hashlib import sha256
from itertools import product
import json
import math
from pathlib import Path

import numpy as np
from src import powder as px

DIGEST = '376b9975ab3a375607f87c47aa644a9edd6cb5269f753cd30f183fc0655e0444'
PXRD = 'https://xasdb.lightsource.ca/get_pxrd_data?file=%2FTi%2FIDEAS%2FRutile%2FRutile_PXRD%2FRutile.csv'
WL = .68920
PROBE = 11.25
GRID = tuple(product((.01,.03,.05),(.005,.015,.03)))
PRIMARY = GRID.index((.03,.015))

# Both Canadian Light Source Rutile records share these nine MP candidates.
# Local chunk prefix, reported symbol, SHA256 of canonical ordered structure JSON.
MATERIALS = {
    'mp-aaaaaapa': ('994bbf4c','I4_1/amd','30da1fa9865957652c73a84c766a9c6476e46ce519b6d362d944fcd88d150543'),
    'mp-aaaaaaqo': ('994bbf4c','P2_1/c','af61155f11ab744ea6a01447ec7c2713e07953f08941bbe358dac7c5493010fb'),
    'mp-aaaaacdj': ('bbee0690','Pbcn','07fa0e1d9451d53847946455db6443f4cb63774c68f655dea167d46bba8e2fec'),
    'mp-aaaaacsu': ('7cc02271','Pbca','ee3dab4b7d58fbd63ad7bf5a8749c38685b1ab50a3683b4357f3a8be3b64cf6f'),
    'mp-aaaaadyf': ('532a5505','P4_2/mnm','de72c857530531ef7f679f9f6c8d1f57c8049a44b5ee3d6a14bb4dccb5aee76c'),
    'mp-aaaaanov': ('32e98822','Pnma','2c29ac542aa22be844677ba1671cbb3660c82540f7254e0cac4aa8563ccf21c1'),
    'mp-aaabfnyk': ('699f10d5','C2/m','a63d9b402103f1e45e072afb7263a2ebc6733598ec02adeb0d04c79418f9cd07'),
    'mp-aaablhxo': ('fcfe3075','Cmm2','5d79d22f19a1526452216a9121130e74ce2171ff410947359249a3015dcf457d'),
    'mp-aaacqjsh': ('d49d4b68','Pnma','3df0e1ecdef23ee1bd0f780dc22fba5cbee393ec699a906edf532caf03f1c6a7'),
}


def design():
    return dict(scope='retrospective-pxrd-geometry', assignment=None,
                sample_identity_verified=False, uses_xas=False, refinement=False,
                eligible_for_material_ranking=False, wavelengths_fitted=False,
                source=dict(url=PXRD,sha256=DIGEST,creator='Reid J.',license='CC BY 4.0',
                            facility='CLS',beamline='CMCF-BM',links=['51p87x','6dulk2'],
                            linked_xas_doi='10.20383/103.01329',patterns=1),
                settings=dict(wavelength_assumed_angstrom=WL,
                              peak_distance_samples=px.PEAK_SEPARATION,
                              extinction_per_species=px.EXTINCTION,
                              ring_width_deg=px.RING_WIDTH_DEG,
                              primary_index=PRIMARY,probe_two_theta_deg=PROBE))


def structures(root):
    folder = Path(root)/'.cache'/'canonical_xas'
    for prefix in sorted({s[0] for s in MATERIALS.values()}):
        files = list(folder.glob(prefix+'*.json'))
        if len(files) != 1:
            raise ValueError('missing or ambiguous MP snapshot '+prefix)
        source = files[0].read_bytes()
        docs = json.loads(source)['data']
        for mid,(key,symbol,digest) in MATERIALS.items():
            if key!=prefix:
                continue
            d, = (d for d in docs if d['material_id']==mid)
            s = d['structure']
            content = json.dumps(s,sort_keys=True,separators=(',',':'),allow_nan=False)
            if (sha256(content.encode()).hexdigest()!=digest or d['deprecated']
                    or d['formula_pretty']!='TiO2' or d['symmetry']['symbol']!=symbol
                    or not all(s['lattice']['pbc'])):
                raise ValueError('wrong or changed MP structure '+mid)
            positions,names = [],[]
            for site in s['sites']:
                species, = site['species']
                if species['occu']!=1.:
                    raise ValueError('partial occupancy')
                positions.append(site['abc'])
                names.append(species['element'])
            if set(names)!={'Ti','O'} or names.count('O')!=2*names.count('Ti'):
                raise ValueError('unexpected stoichiometry')
            info = dict(symbol=symbol,structure_sha256=digest,source_sha256=sha256(source).hexdigest(),
                        atoms=len(names))
            yield mid,info,(s['lattice']['matrix'],positions,names)


def leaders(rows,nobs,j):
    scores = {m:2*r['matches'][j]/(nobs+r['rings']) for m,r in rows.items()}
    return sorted(m for m,s in scores.items() if s==max(scores.values()))


def run(atlas_root,csv_path):
    raw = Path(csv_path).read_bytes()
    if sha256(raw).hexdigest()!=DIGEST:
        raise ValueError('unexpected PXRD fingerprint')
    x,y,pad = px.measured(raw.decode('utf-8-sig'),WL)
    bounds = [float(x[0]),float(x[-1])]
    observed = {p:px.peaks(x,y,p) for p,t in GRID}
    peaks = {p:px.q_of(a,WL) for p,a in observed.items()}
    rows = {}
    for mid,info,basis in structures(atlas_root):
        sim = px.reflections(*basis,WL,bounds)
        angles = sim.pop('angles')
        calc = px.q_of(angles,WL)
        metrics = [px.match(peaks[p],calc,t) for p,t in GRID]
        nearest = int(np.argmin(abs(calc-px.q_of(PROBE,WL))))
        rows[mid] = dict(**info,**sim,rings=len(calc),
                         nearest_to_probe_deg=float(angles[nearest]),
                         primary=metrics[PRIMARY],matches=[v['matched'] for v in metrics])
    grid = [dict(prominence=p,tolerance=t,observed=len(peaks[p]),
                 probe_detected=bool(PROBE in observed[p]),first=leaders(rows,len(peaks[p]),j))
            for j,(p,t) in enumerate(GRID)]
    data = dict(**design(),candidates=rows,grid=grid,
                measurement=dict(points=len(x),trailing_zeros=pad,range_deg=bounds,
                                 gaps=int(np.count_nonzero(np.diff(x)>.015))))
    verify(data)
    return data


def verify(data):
    """Consistency only. Verification of the input files requires run()."""
    def need(ok):
        if not ok:
            raise ValueError('inconsistent PXRD summary')
    for k,v in design().items():
        need(data[k]==v)
    rows,grid = data['candidates'],data['grid']
    need(set(rows)==set(MATERIALS) and len(grid)==len(GRID))
    need(data['measurement']==dict(points=3595,trailing_zeros=3,range_deg=[2.,37.98],gaps=4))
    for m,r in rows.items():
        _,symbol,digest = MATERIALS[m]
        need(r['symbol']==symbol and r['structure_sha256']==digest)
        need(len(r['source_sha256'])==64 and r['atoms']>0 and r['atoms']%3==0)
        need(0<r['rings']<=r['friedel_pairs']-r['extinct']<=r['friedel_pairs'])
        need(2.<=r['nearest_to_probe_deg']<=37.98)
        need(len(r['matches'])==len(GRID))
        primary = r['primary']
        n = r['matches'][PRIMARY]
        need(primary['matched']==n)
        need(primary['f1']==2*n/(r['rings']+grid[PRIMARY]['observed']))
        error = primary['mean_abs_relative_q']
        need((not n and error is None) or (n and error is not None and
             math.isfinite(error) and 0<=error<=GRID[PRIMARY][1]))
    for j,((p,t),g) in enumerate(zip(GRID,grid,strict=True)):
        n = g['observed']
        need(n>0 and g['prominence']==p and g['tolerance']==t)
        need(g['first']==leaders(rows,n,j))
        for r in rows.values():
            count = r['matches'][j]
            need(isinstance(count,int) and 0<=count<=min(r['rings'],n))
            if j and GRID[j-1][0]==p:
                need(n==grid[j-1]['observed'] and count>=r['matches'][j-1])
                need(g['probe_detected']==grid[j-1]['probe_detected'])


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--atlas-root',type=Path,required=True)
    parser.add_argument('--csv',type=Path,required=True)
    args = parser.parse_args()
    print(json.dumps(run(args.atlas_root,args.csv), allow_nan=False,sort_keys=True,indent=2))
