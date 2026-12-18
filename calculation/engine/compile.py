"""Local macOS build. Never modify the input distribution or installed binaries."""
import os,shutil,subprocess,zipfile
from pathlib import Path
here=Path(__file__).resolve().parent
out=here.parent/'.build'
out.mkdir(exist_ok=True)
(out/'tmp').mkdir(exist_ok=True)
os.environ['TMPDIR']=str(out/'tmp')
os.environ['CLANG_MODULE_CACHE_PATH']=str(out/'tmp'/'clang')
src=out/'feff10/src'
archive=Path(os.environ.get("FEFF_ZIP",here.parents[3]/'feff10.zip'))
with zipfile.ZipFile(archive) as z:
    for name in z.namelist():
        if name=='feff10/LICENSE' or (name.startswith('feff10/src/') and not name.endswith(('.o','.mod','.a'))):
            if not (out/name).resolve().is_relative_to(out): raise ValueError(name)
            if not (out/name).exists() or name.endswith('/gglu.f90'):
                z.extract(name,out)
    original=z.read('feff10/src/FMS/gglu.f90').decode()
shutil.copyfile(out/'feff10/LICENSE',here/'FEFF-LICENSE')
shutil.copyfile(src/'PAR/sequential.src',src/'PAR/parallel.f90')
def call(*args):
    with (out/'build.log').open('a') as log:
        subprocess.run(args,check=True,cwd=src,stdout=log,stderr=subprocess.STDOUT)
for name in ('stock','blas','schur'):
    (out/name).mkdir(exist_ok=True)
def link(name):
    args=[] if name=='stock' else ['DEPTYPE=_MKL','LDFLAGS=-framework Accelerate'+(' ../../schur.o -lc++' if name=='schur' else '')]
    call('make','-s','EXECDIR=../../'+name,*args,'fms','pot')
link('stock')
link('blas')
call('clang++','-std=c++17','-O3','-c',here/'embedding.cpp','-o',out/'schur.o')
call('clang++','-dynamiclib',out/'schur.o','-framework','Accelerate','-o',out/'solver.dylib')
marker="  ! --- invert matrix by LU decomposition"
assert original.count(marker)==1
patch="""  ! Based on or developed using Distribution: FEFF10.0 Copyright (c) 2020 FEFF Project, University of Washington and SLAC National Accelerator Laboratory. All rights reserved.
  if (nsp.eq.1.and.ipi.eq.ipf.and.i0(ipi).eq.0.and..not.allocated(gg_full)) then
     ipart=(lipotx(ipi)+1)**2
     if (ipart.lt.istate) then
        call ofp_schur(istate,ipart,istatx,nspx,nspx*(lx+1)**2,g0,tmatrx,g0t,gg(1,1,ipi),info)
        if(info.ne.0) error stop 'OFP Schur failure'
        write(*,*) 'OFP_SCHUR',istate,ipart
        return
     end if
  end if
"""
(src/'FMS/gglu.f90').write_text(original.replace(marker,patch+marker))
link('schur')
print("Built reference, Accelerate and absorber embedding")
