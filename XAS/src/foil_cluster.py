"""Finite non-overlapping neutral Dirac scatterers and a K-hole lifetime.

The cluster is elastic. A positive, finite-width spectral measure acts on
the transition strength BEFORE transmission. Beam averaging is separate.
"""
import numpy as np
from scipy.interpolate import CubicSpline
from scipy.special import spherical_jn, spherical_yn
from . import spinor, scattering
from .atomic_photo import HARTREE_EV, BOHR_M, ALPHA

FWHM = {40:3.840,41:4.140}  # eV, XrayDB K core widths
K = '1s1/2'
SCALE = 8*np.pi**2/3*ALPHA*BOHR_M**2/1.e-22/HARTREE_EV


def _require(ok,reason):
    if not ok:
        raise ValueError(reason)


def cells(step=.25, tail=20000.):
    """Fixed integration bins in kinetic eV. The transfer foil is on the far mesh."""
    _require(step in (.125,.25,.5) and tail in (20000.,60000.),'unregistered mesh')
    edges = [np.arange(0.,240.,step), np.arange(240.,320.,2*step),
             np.arange(320.,800.,8*step), np.arange(800.,1200.,2*step),
             np.geomspace(1200.,20000.,int(128/step)+1)]
    if tail>20000.:
        edges.append(np.geomspace(20000.,tail,129)[1:])
    return np.concatenate(edges)


def broaden(x,edges,y,fwhm):
    """Exact integral of the piecewise-constant source against the Cauchy kernel."""
    x,e,y = (np.asarray(v,float) for v in (x,edges,y))
    _require(x.ndim==e.ndim==y.ndim==1 and x.size and y.size and len(e)==len(y)+1
             and np.isfinite(fwhm) and fwhm>0. and np.all(np.diff(e)>0.)
             and all(np.isfinite(a).all() for a in [x,e,y]) and np.all(y>=0.),'invalid spectral measure')
    out = np.empty_like(x)
    for start in range(0,len(x),96):
        cut = slice(start,start+96)
        u = (e-x[cut,None])*(2./fwhm)
        out[cut] = (np.diff(np.arctan(u),axis=1)@y)/np.pi
    return out


def cross_section(photon,mu):
    x,y = np.asarray(photon,float),np.asarray(mu,float)
    _require(x.shape==y.shape and x.size and np.all(np.isfinite(x)&(x>0.))
             and np.all(np.isfinite(y)&(y>=0.)), 'unphysical absorption')
    return SCALE*x*y


def match(lib,a,kinetic,radius,lmax,scale=1.,*,field=None):
    """Match both components to free-space spinors at a finite potential step."""
    e = np.asarray(kinetic,float)/HARTREE_EV
    _require(a.converged and a.core_hole==0. and a.occupations[K]==2.
             and e.ndim==1 and e.size and np.all((e>0)&np.isfinite(e))
             and 0.<radius<=a.r[-1] and type(lmax) is int and 1<=lmax<=6,'bad scatterer')
    c,z = a.c,a.Z
    k = np.sqrt(e*(2.+e/c**2))
    grid = spinor.radius_mesh(1.e-7,radius,k.max(),scale)
    r = spinor.gaussian_nodes(grid)
    v = CubicSpline(a.r,a.r*a.v,extrapolate=False)(r)/r if field is None else field(r)
    p0 = CubicSpline(a.r,a.large_1s,extrapolate=False)(r)
    q0 = CubicSpline(a.midpoints,a.small_1s,extrapolate=False)(r)
    _require(max(abs(p0[-1]).max(),abs(q0[-1]).max())<1.e-7,'K source outside sphere')
    x = k*radius
    t,d = {},{}
    for j in range(-lmax-1,lmax+1):
        if j==0:
            continue
        l = spinor.ell(j)
        g = np.sqrt(j*j-(z/c)**2)
        ratio = c*(g+j)/z if j>0 else -z/(c*(g-j))
        P,Q,M = spinor.propagate(lib,grid,v,p0,q0,j,e,c,[1.,ratio]).T
        # Exterior derivative constructed from Q. P' itself need not be continuous.
        slope = ((2*c+e/c)*Q-j*P/radius)/k
        f,h = spherical_jn(l,x),spherical_yn(l,x)
        A = P*(h+x*spherical_yn(l,x,derivative=True))-slope*x*h
        B = slope*x*f-P*(f+x*spherical_jn(l,x,derivative=True))
        denom = A+1j*B
        _require(np.all(np.isfinite(denom)&(np.abs(denom)>0.)),'invalid partial wave')
        t[j] = -1j*B/denom
        if l==1:
            d[j] = M/denom*np.sqrt((2.+e/c**2)/(np.pi*k))
    return k,t,d


def single(d):
    return (abs(d[1])**2+2*abs(d[-2])**2)/3.


def cluster(lib,a,kinetic,*,shells=2,lmax=3,fraction=1.,scale=1.):
    _require(0.<fraction<=1. and shells>=1,'overlapping spheres or no environment')
    r,g = scattering.geometry(a.Z,shells)
    dist = np.linalg.norm(r[:,None]-r,axis=2)
    radius = .5*fraction*np.min(dist[dist>0.])
    k,t,d = match(lib,a,kinetic,radius,lmax,scale)
    op = scattering.Cluster(r,g,lmax)
    M = op.strength(k,t,d)
    info = dict(sites=len(r),last_shell_A=float(np.linalg.norm(r[-1])*BOHR_M*1.e10),
                sphere_radius_bohr=float(radius),group_order=len(g),lmax=lmax,
                full_unknowns=len(r)*(lmax+1)**2*12,reduced_unknowns=op.size,
                partial_wave_unitarity_error=float(max(abs(abs(1.+2.*v)-1.).max() for v in t.values())))
    return single(d),M,info


def isolated(lib,a,e0,mid):
    """Neutral continuum in the long atom box, split solely to bound radial steps."""
    y = np.zeros_like(mid)
    for lo,hi in zip([0.,240.,1200.,5000.,20000.],[240.,1200.,5000.,20000.,np.inf]):
        mask = (mid>=lo)&(mid<hi)
        if mask.any():
            w = mid[mask]+e0
            y[mask] = spinor.partial(lib,a,K,w,e0)/(SCALE*w)
    return y
