"""Controls on Aichi TiO2 specimens. Surface missing candidates explicitly."""
from pathlib import Path
import json
import argparse

from . import aichi_ti
from .candidates_check import load_mp, PHASES
from .transfer import experimental_bank, panel, check_panel
from src.candidates import signal


def compute(root,index,screen):
    scans={p:aichi_ti.load_scan(root,p) for p in aichi_ti.PHASES}
    queries={s.product:(p.title(),s.energy_eV,signal('transmission',s.i0,s.it)) for p,s in scans.items()}
    bmm=experimental_bank(root,index,screen)['NSLS-II']
    mats=screen['candidates']
    data=load_mp(root,{(k[3:],'Ti','K') for k in mats})[0]
    mp={}
    for (mid,_,_),v in data.items():
        if v['fingerprint']!=mats['mp-'+mid]['fingerprint']:
            raise ValueError('changed archive')
        mp['mp-'+mid]=(v['phase'] or v['symbol'],v['x'],v['y'])
    out=dict(MP=panel(queries,mp),
             subset=panel(queries,{k:v for k,v in mp.items() if v[0] in PHASES.values()}),
             BMM=panel(queries,bmm))
    verify(out,screen)
    return out


def verify(doc,screen):
    refs={k:d['phase'] or d['symbol'] for k,d in screen['candidates'].items() if d['fingerprint']}
    expected_refs={'MP':refs,'subset':{k:v for k,v in refs.items() if v in PHASES.values()},
                   'BMM':{k:r['label'] for k,r in screen['rows'].items() if r['facility']=='NSLS-II'}}
    products={s.product:p.title() for p,s in aichi_ti.PHASES.items()}
    if doc.keys()!=expected_refs.keys():
        raise ValueError('unexpected control')
    for k,d in doc.items():
        check_panel(d)
        if d['references']!=expected_refs[k] or {s:r['label'] for s,r in d['queries'].items()}!=products:
            raise ValueError('unexpected Aichi phase or reference set')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--atlas-root',type=Path,required=True)
    parser.add_argument('--index',type=Path,required=True)
    args=parser.parse_args()
    screen=json.loads((Path(__file__).parents[1]/'results/candidates.json').read_text())
    print(json.dumps(compute(args.atlas_root,args.index,screen),sort_keys=True,indent=2,allow_nan=False))
