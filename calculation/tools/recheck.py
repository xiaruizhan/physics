"""Local, independent cross-checks for registered Atlas and solver evidence."""
import argparse,hashlib,json
from pathlib import Path
from statistics import median
from itertools import combinations
import re
import numpy as np
from ofp import read,require,registry,ROOT,digest

def sha(f):
    with f.open('rb') as data:return hashlib.file_digest(data,'sha256').hexdigest()

def proof(folder,item):
    value=item['output']['runHash']
    sources={'parity-runtime':'timing.json','parity-response':'replicas.json'}
    for dest in folder.glob(item['plan']+'-*'):
        if not dest.is_dir():continue
        if item['plan']=='scf-density':
            data={}
            if len(list(dest.glob('*/metrics.json')))!=8:continue
            for m in ('FeO','Pd'):
                rows=[read(dest/(m+str(i))/'metrics.json') for i in range(4)]
                data[m]=[[rows[0],rows[3]],[rows[1],rows[2]]]
        else:
            f=dest/sources[item['plan']]
            if not f.is_file():continue
            data=read(f)
        if digest(data)==value:return dest,data
    raise ValueError('missing local evidence for '+item['plan'])

def check_scf(item,folder,ref):
    dest,data=proof(folder,item)
    for m,runs in data.items():
        for i,(group,trial) in enumerate([(0,0),(1,0),(1,1),(0,1)]):
            path=dest/(m+str(i))
            row=runs[group][trial]
            for k,f in [('input','feff.inp'),('log','log.txt'),('spectrum','xmu.dat')]:
                require(sha(path/f)==row[k],'changed local input, output or log')
            log=(path/'log.txt').read_text(errors='replace')
            require(bool(group)==('OFP_MIX' in log) and bool(row['flags'])==('IEEE_' in log),'mixing, flags')
            require(int(re.search(r'Convergence reached in\s+(\d+)',log)[1])==row['iterations'],'convergence')
            raw=np.loadtxt(path/'xmu.dat')
            x=ref[m]['edge']+10+np.arange(121)/4
            y=np.interp(x,raw[:,0],raw[:,3])
            y/=((sum(y[1:-1])+(y[0]+y[-1])/2)/120)
            np.testing.assert_allclose(row['mu'],y,atol=1e-12,rtol=0)
            errors=[sum(abs(y-s['mu']))/121 for s in ref[m]['scans']]
            np.testing.assert_allclose(row['loss'],errors,atol=1e-12,rtol=0)
            require(abs(row['wall']-sum(row['times'].values()))<1e-9 and len(row['times'])==12,'wall time')
        for group,trial in enumerate(runs):
            table=next(t for t in item['output']['tables'][0]['rows'] if t[0]==m and t[1]==('Anderson' if group else 'Broyden'))
            require(round(median(t['wall'] for t in trial),3)==table[4] and table[2]==trial[0]['iterations'],'public timing')
    return '8/8 logs, inputs, spectra, 12 processes, paired timing and per-scan losses'

def check_projection(item,folder):
    _,data=proof(folder,item)
    for row,summary in zip(data,item['output']['tables'][1]['rows'],strict=True):
        ref=np.asarray(row['ref'])
        delta=max(abs(ref-np.asarray(row['raw'])))/max(ref)
        require(delta<1e-8 and float('%.4g'%delta)==summary[5],'response mismatch')
    return '4/4 projected spectral arrays'

def check_batch(item,folder):
    dest,data=proof(folder,item)
    for i,(trial,summary) in enumerate(zip(data,item['output']['tables'][0]['rows'],strict=True)):
        both=[]
        for k in range(2):
            with np.load(dest/f'batch-{i}-{k}.npz',allow_pickle=False) as f:
                np.testing.assert_allclose(f['energy'],np.linspace(0,40,161),atol=1e-12)
                pair={m:f[m].tolist() for m in ('FeO','Pd')}
            require(digest(pair)==trial[k]['signal'],'changed run output')
            require(trial[k]['wall']>=sum(trial[k]['stages'].values()),'timing order')
            both.append(pair)
        for m in both[0]:
            np.testing.assert_allclose(both[0][m],both[1][m],rtol=1e-8,atol=1e-15)
        require(round(trial[0]['wall']/trial[1]['wall'],4)==summary[-1],'speed ratio')
    return '6/6 alternating pairs and 24 raw spectral arrays'

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--workspace',type=Path,required=True)
    p.add_argument('--atlas',type=Path,required=True)
    opts=p.parse_args()
    folder=opts.workspace.resolve()
    raw=read(ROOT/'dist/calculation/evaluation.json')
    records=registry()['records']
    def record(name):return next(v for v in records.values() if v['plan']==name)
    item=record('atlas-residuals')
    require(sha(folder/'inventory.jsonl.gz')==item['files']['inventory'] and sha(folder/'support.json')==item['files']['support'],'coverage changed')
    for key in ['catalog','mp','physics']:
        require(sha(opts.atlas/'xas_atlas/.data'/(key+'.sqlite'))==item['files']['index/'+key],'atlas index mismatch')
    print('Atlas catalog, MP, physics, journal, support')
    print(check_scf(record('scf-density'),folder,raw['reference']['systems']))
    print(check_projection(record('parity-response'),folder))
    print(check_batch(record('parity-runtime'),folder))
    # Replay non-timing output. Runs happen locally, with no effect on registration.
    from ofp import execute
    from xas_study import runner
    d=registry()
    for name in ['atlas-residuals','cross-source','facility-repeat','cluster-response','atlas-map']:
        plan=d['plans'][name]
        op,files=runner(opts.atlas.resolve(),folder,name)
        actual=execute(plan,raw,d['people'],op,files)['output']
        saved=record(name)['output']
        if name=='cluster-response':
            for a,b in zip(actual['tables'][1]['rows'],saved['tables'][1]['rows'],strict=True):
                a[3]=b[3]='excluded-clock'
        require(actual==saved,'local replay mismatch '+name)
        print('replayed',name)
if __name__=='__main__':main()
