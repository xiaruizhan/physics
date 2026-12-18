"""Compile a private copy of the FEFF pot target. Only metrics leave the work directory."""
import zipfile,os,re,subprocess,shutil,tempfile,time
from pathlib import Path
from statistics import median
import numpy as np
from ofp import ROOT,require,dump
from atlas_data import filehash
from workbench import deck,MODULES

def rebuild(work):
    build=Path(os.environ.get('OFP_BUILD',ROOT.parent.parent/'platform/.build')).resolve()
    src=work/'feff10/src'
    shutil.copytree(build/'feff10/src',src)
    # Restore the baseline scatterer even if a previous experiment built Schur.
    with zipfile.ZipFile(os.environ.get('FEFF_ZIP',ROOT.parents[3]/'feff10.zip')) as z:
        (src/'FMS/gglu.f90').write_bytes(z.read('feff10/src/FMS/gglu.f90'))
    (work/'bin').mkdir()
    f=src/'POT/broydn.f90'
    old=f.read_text()
    left=old.index('      if (iscmt.gt.1) then',old.index('330  continue'))
    right=old.index('      x0 = 8.8d0',left)
    bridge="""! Based on or developed using Distribution: FEFF10.0 Copyright (c) 2020 FEFF Project,
! University of Washington and SLAC National Accelerator Laboratory. All rights reserved.
      call ofp_mix(iscmt,ca,nph,ilast,wt,edenvl,frho(1,0,iscmt),rhoval,imstat,resnorm)
      write(*,*) 'OFP_MIX', iscmt, imstat, resnorm
"""
    f.write_text(old[:left]+bridge+old[right:])
    with (work/'build.log').open('w') as log:
        def run(*cmd):
            subprocess.run(cmd,check=True,cwd=src,stdout=log,stderr=subprocess.STDOUT,timeout=180,
                           env=dict(os.environ,CLANG_MODULE_CACHE_PATH=str(work/'clang')))
        run('clang++','-O3','-std=c++17','-c',ROOT/'engine/mixing.cpp','-o',work/'mix.o')
        run('make','-s','EXECDIR=../../bin','DEPTYPE=_MKL','LDFLAGS=-framework Accelerate ../../mix.o -lc++','pot')
    runtime=Path(os.environ.get('FEFF_SEQ',Path.home()/'.local/share/xas-feff-runtime/feff10/bin/Seq'))
    paths={m:build/'blas'/m if m in ('pot','fms') else runtime/m for m in MODULES}
    paths['candidate']=work/'bin/pot'
    sig={m:filehash(p) for m,p in paths.items()}
    sig['bridge']=filehash(f)
    return paths,sig

def trial(paths,work,material,new,ref):
    text=deck((ROOT/'engine/inputs'/material/'base.inp').read_text().splitlines(),
              dict(components=dict(hole='fsr',potential='scf')))
    work.mkdir()
    (work/'feff.inp').write_text(text)
    env=dict(os.environ,TMPDIR=str(work),VECLIB_MAXIMUM_THREADS='1',OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1')
    times={}
    with (work/'log.txt').open('w') as log:
        for mod in MODULES:
            start=time.perf_counter()
            p=paths['candidate' if new and mod=='pot' else mod]
            subprocess.run([p],cwd=work,env=env,stdout=log,stderr=subprocess.STDOUT,check=True,timeout=240,stdin=subprocess.DEVNULL)
            times[mod]=time.perf_counter()-start
    msg=(work/'log.txt').read_text(errors='replace')
    conv=re.search(r'Convergence reached in\s+(\d+)',msg)
    markers=re.findall(r'OFP_MIX\s+(\d+)\s+(-?\d+)\s+(\S+)',msg)
    require(bool(markers)==new,'candidate marker mismatch')
    x,y=np.loadtxt(work/'xmu.dat',usecols=(0,3)).T
    grid=ref['edge']+np.linspace(10.,40.,121)
    require(x[0]<=grid[0] and x[-1]>=grid[-1] and np.all(np.diff(x)>0) and np.isfinite(y).all(),'grid coverage')
    yy=np.interp(grid,x,y)
    scale=np.trapezoid(yy)/120
    require(scale>0,'invalid area')
    yy/=scale
    loss=[float(np.mean(np.abs(yy-s['mu']))) for s in ref['scans']]
    res=dict(times=times,wall=sum(times.values()),mu=yy.tolist(),loss=loss,iterations=int(conv[1]) if conv else None,
             history=markers,flags=sorted(set(re.findall(r'IEEE_\w+',msg))),input=filehash(work/'feff.inp'),
             spectrum=filehash(work/'xmu.dat'),log=filehash(work/'log.txt'))
    (work/'metrics.json').write_text(dump(res))
    return res

def compare(paths,work,ref):
    result={}
    rows=[];metrics=[];gains=[];fails=0;warn=0
    for m in ref:
        runs=[[],[]]
        for i,new in enumerate([False,True,True,False]):
            r=trial(paths,work/(m+str(i)),m,new,ref[m])
            runs[int(new)].append(r)
            fails+=int(not r['iterations'])
            warn+=int(bool(r['flags']))
        require(len({r['input'] for group in runs for r in group})==1,'input differs')
        result[m]=runs
        for k,group in enumerate(runs):
            r=group[0]
            require(np.max(np.abs(np.subtract(group[0]['mu'],group[1]['mu'])))<1e-9,'nonrepeatable curve')
            rows.append([m,'Anderson' if k else 'Broyden',r['iterations'] or '未收敛',
                         round(median(t['times']['pot'] for t in group),3),round(median(t['wall'] for t in group),3),
                         round(float(np.mean(r['loss'])),6),sum(int(t[1])<0 for t in r['history'])])
        gains.append(rows[-2][4]/rows[-1][4])
        metrics.append([m,round(gains[-1],3),round(float(np.max(np.abs(np.subtract(runs[0][0]['mu'],runs[1][0]['mu'])))),7),
                        sum(a<b for a,b in zip(runs[1][0]['loss'],runs[0][0]['loss'])),len(ref[m]['scans'])])
    from ofp import digest
    return dict(finding='新求解器对照原版的整链加速比为 '+'、'.join(f'{m} {x:.2f}×' for m,x in zip(ref,gains))+f'。{fails} 次未收敛，{warn} 次出现浮点告警。',
                limits='每个体系按原版、新版、新版、原版各跑一遍。时间为十二段进程耗时之和，含进程启动。两次重复不足以证明稳定提速。任何浮点告警都阻止晋级。',
                next='先定位未收敛和浮点告警，验证固定点与电荷守恒，再独立扩展材料。',runHash=digest(result),
                tables=[dict(title='成对实测',headers=['材料','求解器','迭代','电子势 / s','全程 / s','MAE','回退'],rows=rows),
                        dict(title='相对原实现',headers=['材料','加速比','最大谱差','改善扫描','扫描数'],rows=metrics)])
