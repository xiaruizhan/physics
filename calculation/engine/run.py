"""Timed FEFF10 dev campaign. Run serially, in fresh private working directories."""
import os, platform, subprocess, re, json, hashlib, tempfile, time, random, shutil
from pathlib import Path
from datetime import datetime
import numpy as np
here=Path(__file__).resolve().parent
base=here.parent
build=base/'.build'
runtime=Path(os.environ.get("FEFF_SEQ",Path.home()/'.local/share/xas-feff-runtime/feff10/bin/Seq'))
modules='rdinp atomic pot screen opconsat xsph fms mkgtr path genfmt ff2x sfconv'.split()
threads={'VECLIB_MAXIMUM_THREADS':'1','OMP_NUM_THREADS':'1','OPENBLAS_NUM_THREADS':'1'}
def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()

def execute(root,job,material,rep):
    target=root/job['id']/str(rep)/material
    target.mkdir(parents=True)
    source=here/'inputs'/material
    lines=(source/'base.inp').read_text().splitlines()
    lines=[x for x in lines if not x.startswith('SCF')]
    lines.insert(1,'COREHOLE '+job['hole'])
    if job['scf']: lines.insert(2,'SCF 4.0 0 35 0.2 3')
    (target/'feff.inp').write_text('\n'.join(lines)+'\n')
    meta={'stages':{},'valid':False,'input':sha(target/'feff.inp')}
    try:
        with tempfile.TemporaryDirectory(dir=build) as scratch, (target/'log.txt').open('wb') as log:
            shutil.copyfile(target/'feff.inp',Path(scratch)/'feff.inp')
            env=dict(os.environ,**threads,TMPDIR=scratch)
            start=time.perf_counter()
            for mod in modules:
                # Keep POT identical within each SCF pair: only change the final FMS solve.
                exe=build/job['backend']/mod if mod=='fms' else (build/'blas'/mod if mod=='pot' else runtime/mod)
                t=time.perf_counter()
                subprocess.run([exe],cwd=scratch,env=env,stdout=log,stderr=subprocess.STDOUT,timeout=180,check=True)
                meta['stages'][mod]=time.perf_counter()-t
            meta['wall']=time.perf_counter()-start
            shutil.copyfile(Path(scratch)/'xmu.dat',target/'xmu.dat')
        txt=(target/'log.txt').read_text(errors='replace')
        x=np.loadtxt(target/'xmu.dat')
        if x.ndim!=2 or len(x)<30 or not np.isfinite(x).all() or np.diff(x[:,0]).min()<=0:
            raise ValueError("invalid xmu")
        if job['scf'] and not re.search(r'Convergence reached in',txt):
            raise ValueError("SCF did not converge")
        calls=re.findall(r'OFP_SCHUR\s+(\d+)\s+(\d+)',txt)
        if (job['backend']=='schur')!=bool(calls): raise ValueError("route mismatch")
        meta.update(valid=True,xmu=sha(target/'xmu.dat'),log=sha(target/'log.txt'),
                    calls=len(calls),shape=calls[0] if calls else None,
                    scf=[float(v) for v in re.findall(r'Charge distance=\s*([.\deE+-]+)',txt)],
                    messages=sorted({l.strip() for l in txt.splitlines() if any(key in l.lower() for key in ('ieee_', 'warning','unreliable'))}))
    except Exception as e:
        meta.update(error=str(e))
    (target/'record.json').write_text(json.dumps(meta,indent=2))
    print(job['id'],rep,material,meta.get('wall'),meta['valid'],meta.get('error',''),flush=True)
    return meta['valid']

def main():
    jobs=[dict(id=b+'-'+hole.lower()+('-scf' if scf else ''),backend=b,scf=scf,hole=hole)
          for scf,hole in [(False,'none'),(False,'FSR'),(True,'FSR')]
          for b in (['blas','schur'] if scf else ['stock','blas','schur'])]
    rng=random.Random(122)
    root=base/'runs'/('feff-'+datetime.now().strftime('%Y%m%d-%H%M%S'))
    root.mkdir(parents=True)
    print(root,flush=True)
    bins=[runtime/m for m in modules if m not in ('pot','fms')]+[build/'blas/pot']+[build/b/'fms' for b in ('stock','blas','schur')]
    repcount=int(os.environ.get('REPEATS','3'))
    plan=dict(version='XAS-K/0.2.0',cpu=subprocess.check_output(['sysctl','-n','machdep.cpu.brand_string'],text=True).strip(),
              os=platform.platform(),threads=threads,jobs=jobs,repeats=repcount,materials=['FeO','Pd'],
              binaries={p.parent.name+'/'+p.name:sha(p) for p in bins},
              sources={p.name:sha(p) for p in [here/'embedding.cpp',here/'compile.py',here/'run.py']})
    (root/'plan.json').write_text(json.dumps(plan,indent=2))
    failures=set()
    for i in range(1,repcount+1):
        order=list(jobs)
        rng.shuffle(order)
        for j in order:
            if j['id'] in failures: continue
            for m in plan['materials']:
                if not execute(root,j,m,i): failures.add(j['id'])
    print("Failed",failures)
if __name__=='__main__': main()
