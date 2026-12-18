"""Convert one complete FEFF batch into unranked records after input and output checks."""
import argparse
import json
import sys
from pathlib import Path
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from build import BASE, load, require, digest, measure, registry, MODULES

def export(folder, dest):
    plan = load(folder/'plan.json')
    ref = load(BASE/'reference/xas-k.json')
    layouts = registry('architectures')
    registered = {row['variant']:row for row in registry('submissions').values() if row['id'].startswith('M')}
    require(plan['version']==ref['version'] and plan['repeats']==3 and
            set(plan['materials'])==set(ref['systems']), 'wrong experiment')
    pending = {}
    for job in plan['jobs']:
        variant=job['id']
        baseline=registered[variant]
        key='trial-'+variant
        item=dict(id=key,task='xas-k',architecture=baseline['architecture'],components=baseline['components'],
                  source='engine/run.py',variant=variant,cohort=folder.name,machine=plan['cpu'],
                  protocol=plan['version'],systems={})
        require(baseline['components']['response']==job['backend'] and
                (baseline['architecture']=='A02')==job['scf'] and
                baseline['components']['hole']==job['hole'].lower(), 'variant mismatch')
        for mat, meta in ref['systems'].items():
            trials=[]
            target=meta['edge']+np.linspace(10,40,121)
            raw=(BASE/'engine/inputs'/mat/'base.inp').read_text()
            expected=[x.rstrip() for x in raw.splitlines() if not x.startswith('SCF')]
            expected.insert(1,'COREHOLE '+job['hole'])
            if job['scf']:expected.insert(2,'SCF 4.0 0 35 0.2 3')
            for rep in range(1,4):
                path=folder/variant/str(rep)/mat
                rec=load(path/'record.json')
                require(rec['valid'] and set(rec['stages'])==set(MODULES),'incomplete run')
                for k,name in [('input','feff.inp'),('log','log.txt'),('xmu','xmu.dat')]:
                    require(rec[k]==digest(path/name),'file hash mismatch: '+str(path/name))
                actual=(path/'feff.inp').read_text().splitlines()
                require(actual[0].startswith('TITLE ') and [s.rstrip() for s in actual[1:]]==expected[1:],'input changes')
                log=(path/'log.txt').read_text()
                require(('OFP_SCHUR' in log)==(job['backend']=='schur'),'incorrect FMS route')
                if job['scf']:require('Convergence reached in' in log and rec['scf'],'SCF failed')
                data=np.loadtxt(path/'xmu.dat')
                require(np.isfinite(data).all() and np.all(np.diff(data[:,0])>0) and
                        data[0,0]<=target[0] and data[-1,0]>=target[-1],'invalid output')
                y=np.interp(target,data[:,0],data[:,3])
                scale=np.trapezoid(y)/120
                require(scale>0,'invalid normalization')
                y/=scale
                if rep==1: first=y
                else: require(np.max(abs(y-first))<=1e-7,'inconsistent output')
                trials.append({k:rec[k] for k in ('stages','wall','xmu','scf')})
            item['systems'][mat]=dict(mu=first.tolist(),trials=trials)
        item['tags']=dict(algorithm=variant, systems=sorted(item['systems']),
                          observable=load(BASE/'tasks/xas-k.json')['observable'])
        measure(item,layouts[item['architecture']],ref)
        pending[key]=item
    for item in pending.values():
        control=next(x for x in pending.values() if x['components']==dict(item['components'],response='blas'))
        require(all(np.max(abs(np.subtract(d['mu'],control['systems'][m]['mu'])))<=2e-5
                    for m,d in item['systems'].items()),'non-equivalent kernel')
    dest.mkdir(parents=True,exist_ok=False)
    for k, obj in pending.items():
        (dest/(k+'.json')).write_text(json.dumps(obj,indent=2,allow_nan=False)+'\n')
    print(len(pending),'candidate records written to',dest)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('batch',type=Path)
    parser.add_argument('--out',type=Path)
    args=parser.parse_args()
    export(args.batch,args.out or args.batch/'candidates')
