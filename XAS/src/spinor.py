"""Spherical, neutral-field, length-gauge E1 photoionization in atomic units."""
import ctypes as ct
from contextlib import contextmanager
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import numpy as np
from scipy.interpolate import CubicSpline
from scipy.special import spherical_jn, spherical_yn
from .atomic_photo import HARTREE_EV, ALPHA, BOHR_M


@contextmanager
def build_kernel():
    root=Path(__file__).resolve().parents[1]
    scratch=root.parent.parent/'platform/.build/tmp'
    with tempfile.TemporaryDirectory(dir=scratch if scratch.is_dir() else None) as tmp:
        darwin=sys.platform=='darwin'
        out=Path(tmp)/('spinor.dylib' if darwin else 'spinor.so')
        subprocess.run([os.environ.get('CXX','c++'),'-std=c++17','-O3','-fno-fast-math','-ffp-contract=off','-fPIC',
                        '-dynamiclib' if darwin else '-shared',str(root/'native/spinor.cpp'),
                        '-o',str(out)],check=True,env=dict(os.environ,TMPDIR=tmp))
        func=ct.CDLL(str(out)).xas_spinor_v1
        buf=np.ctypeslib.ndpointer(dtype=np.float64,ndim=1,flags=('C_CONTIGUOUS','ALIGNED'))
        func.argtypes=[buf,ct.c_size_t,ct.c_double,buf,ct.c_size_t,
                       ct.c_double,ct.c_double,buf,ct.c_size_t]
        func.restype=ct.c_int
        yield func


def ell(kappa):
    return kappa if kappa>0 else -kappa-1


def branches(kappa):
    """Isotropic dipole weights, with the common factor 1/3 outside the sum."""
    if not isinstance(kappa,int) or not kappa:
        raise ValueError('invalid angular momentum')
    j=abs(kappa)-.5
    ans=[]
    for step,p in [(-1,(j*j-.25)/(j*(2*j+1))),(0,.25/(j*(j+1))),
                   (1,((j+1)**2-.25)/((j+1)*(2*j+1)))]:
        if p>0:
            m=abs(kappa)+step
            k=m if abs(ell(kappa)-m)==1 else -m
            ans.append((k,p))
    return ans


def radius_mesh(start,end,kmax,scale):
    """Switch from log spacing to a uniform upper bound on the free phase step."""
    if not (0<start<end<=200 and 0<kmax<1000 and 0.1<=scale<=2):
        raise ValueError('invalid radial range, mesh or momentum')
    dt=.009*scale
    step=.045*scale/max(kmax,.1)
    join=min(end,max(start,step/dt))
    n=max(1,int(np.ceil(np.log(join/start)/dt)))
    grid=np.geomspace(start,join,n+1) if join>start else np.array([start])
    if join==end:
        return grid
    return np.r_[grid,np.linspace(join,end,1+int(np.ceil((end-join)/step)))[1:]]


def gaussian_nodes(grid):
    return grid[:-1,None]+np.diff(grid)[:,None]*(.5+np.array([-1,1])/np.sqrt(12.))


def propagate(lib,grid,v,big,small,kappa,energies,c,seed):
    r=gaussian_nodes(grid)
    if not kappa or any(a.shape!=r.shape for a in (v,big,small)):
        raise ValueError('two nodes required for each cell')
    buf=np.column_stack((np.diff(grid),np.stack((-kappa/r,-v/c,r*big,r*small),axis=-1)
                         .reshape(len(r),8))).ravel()
    e=np.ascontiguousarray(energies,dtype=float)
    if e.ndim!=1:
        raise ValueError('one energy array required')
    out=np.empty(3*e.size)
    status=lib(buf,buf.size,c,e,e.size,*seed,out,out.size)
    if status:
        raise ValueError(f'invalid propagation, status {status}')
    return out.reshape(-1,3)


def radial(lib,grid,v,big,small,z,kappa,energies,c):
    """Energy-normalized continuum moment. Match P and P' at a free boundary."""
    e=np.asarray(energies,float)
    if (not (kappa and 0<=z<c) or not e.size or e.ndim!=1 or
            not np.all(e>0) or not np.isfinite(e).all() or abs(grid[-1]*v[-1,-1])>1.e-4):
        raise ValueError('invalid charge, energy, channel or exterior field')
    l=ell(kappa)
    if z:
        gamma=np.sqrt(kappa*kappa-(z/c)**2)
        ratio=(c*(gamma+kappa)/z if kappa>0 else -z/(c*(gamma-kappa)))
    else:
        ratio=(l+1+kappa)/(2*c*grid[0])
    p,q,m=propagate(lib,grid,v,big,small,kappa,e,c,[1.,ratio]).T
    k=np.sqrt(e*(2+e/c**2))
    x=grid[-1]*k
    dp=((2*c+e/c)*q-kappa*p/grid[-1])/k
    j,y=spherical_jn(l,x),spherical_yn(l,x)
    dj=j+x*spherical_jn(l,x,derivative=True)
    dy=y+x*spherical_yn(l,x,derivative=True)
    amp=np.hypot(p*dy-dp*x*y,dp*x*j-p*dj)
    if not np.all(np.isfinite(amp)) or not np.all(amp>0):
        raise ValueError('invalid boundary amplitude')
    return (m/amp)*np.sqrt((2+e/c**2)/(np.pi*k))


def partial(lib,a,name,photons_eV,threshold_eV,*,scale=1.,end=46.):
    """Partial cross section per atom (Mb), with occupation included exactly once."""
    w=np.asarray(photons_eV,float)
    if (not a.converged or a.core_hole!=0 or name not in a.occupations or not w.size
            or not np.isfinite(w).all() or w.ndim!=1 or min(w)<=0 or not threshold_eV>0
            or not np.isfinite(threshold_eV) or not 0.<end<=a.r[-1]):
        raise ValueError('expected neutral converged atom and valid energies')
    opened=w>threshold_eV
    result=np.zeros_like(w)
    if not opened.any():
        return result
    e=(w[opened]-threshold_eV)/HARTREE_EV
    kmax=np.sqrt(e.max()*(2+e.max()/a.c**2))
    grid=radius_mesh(1.e-7,end,kmax,scale)
    r=gaussian_nodes(grid)
    v=CubicSpline(a.r,a.r*a.v,extrapolate=False)(r)/r
    p=CubicSpline(a.r,a.large[name],extrapolate=False)(r)
    q=CubicSpline(a.midpoints,a.small[name],extrapolate=False)(r)
    if np.max(np.abs([p[-1],q[-1]]))>1.e-6:
        raise ValueError('nonvanishing source at the matching radius')
    for channel,weight in branches(a.kappa[name]):
        m=radial(lib,grid,v,p,q,a.Z,channel,e,a.c)
        result[opened]+=weight*m*m
    return result*(4*np.pi**2/3*ALPHA*BOHR_M**2/1.e-22*a.occupations[name])*(w/HARTREE_EV)


def outer_shells(lib,a,photons_eV,**kwargs):
    return {name:partial(lib,a,name,photons_eV,-energy*HARTREE_EV,**kwargs)
            for name,energy in a.eigenvalues.items() if name!='1s1/2'}
