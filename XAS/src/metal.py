"""Spherical average of superposed neutral atoms in a periodic metal.

Initial reference only, not periodic SCF. Hartree, bohr. Crystal symmetry
makes every site equivalent. Charge outside the disjoint balls determines
a free-electron interstitial density, independently of any measured edge.
"""
from dataclasses import dataclass
from itertools import product
import numpy as np
from scipy.interpolate import CubicSpline
from . import rel_atom, scattering
from .atom import hartree
from .atomic_photo import BOHR_M


def average(r,d,n,s,y):
    """Sum shell multiplicities times the spherical average around the origin."""
    r,d,n,s,y = (np.asarray(x,float) for x in (r,d,n,s,y))
    if (not all(a.ndim==1 and a.size and np.isfinite(a).all() for a in (r,d,n,s,y))
            or d.shape!=n.shape or s.shape!=y.shape or min(r)<=0. or min(n)<=0.
            or min(d)-max(r)<s[0] or max(d)+max(r)>s[-1]):
        raise ValueError('neighbor density outside support')
    # Evaluate integrals relative to a nearby zero to avoid cancellation
    # of the distant tail against a large core contribution.
    keep = max(0,np.searchsorted(s,min(d)-max(r))-5)
    G = CubicSpline(s[keep:],(s*y)[keep:]).antiderivative()
    near = r < .0001
    vals = np.empty_like(r)
    vals[near] = np.sum(n*G(d,1)/d)
    x = r[~near,None]
    vals[~near] = np.sum((G(d+x)-G(d-x))*(n/d),axis=1)/(2.*x[:,0])
    return vals


def lattice(z,cutoff):
    """All atomic sites to cutoff times basal lattice constant."""
    a,c = np.array(scattering.LATTICE[z])*1.e-10/BOHR_M
    h = int(np.ceil(2*cutoff))+1
    R = np.array(list(product(range(-h,h+1),repeat=3)),float)
    if z==41:
        x = np.concatenate([R,R+.5])*a
        volume = .5*a**3
    else:
        uvw = np.concatenate([R,R+[2/3,1/3,.5]])
        x = uvw @ np.array([[a,0,0],[-.5*a,.5*np.sqrt(3)*a,0.],[0.,0.,c]])
        volume = np.sqrt(3)/4*a*a*c
    radii = np.linalg.norm(x,axis=1)
    d,n = np.unique(np.round(radii[(radii>0.)&(radii<=a*cutoff+1.e-8)],10),return_counts=True)
    return volume,d,n


@dataclass(frozen=True)
class Cell:
    radius: float
    interstitial: float
    inner: float
    density: float
    volume: float
    mu: float
    radial: CubicSpline

    def field(self,r):
        """Potential with a common zero at the interstitial level."""
        return self.radial(r)/r-self.interstitial


def cell(a,*,cutoff=5,fraction=1.,overlap=True):
    if not (a.Z in scattering.LATTICE and a.converged and a.core_hole==0.
            and 0.<fraction<=1. and cutoff in (3,4,5,6)):
        raise ValueError('a converged, neutral metal and non-overlapping spheres required')
    per_atom,d,n = lattice(a.Z,cutoff)
    radius = .5*d[0]*fraction
    s = a.r
    count = np.searchsorted(s,radius,side='right')+4
    r = s[:count]
    rho = a.charges/(4.*np.pi*s**2*a.weights)
    stat = hartree(s,a.charges)-a.Z/s
    if overlap:
        dens = rho[:count]+average(r,d,n,s,rho)
        vh = stat[:count]+average(r,d,n,s,stat)
    else:
        dens,vh = rho[:count], stat[:count]
    _,vxc = rel_atom.rlda_xc(dens,a.c)
    spline = CubicSpline(r,r*(vh+vxc),extrapolate=False)
    v0 = float(spline(radius)/radius)
    charge = float(CubicSpline(r,dens*4*np.pi*r*r).integrate(r[0],radius))
    volume = float(per_atom-4*np.pi*radius**3/3)
    if not (volume>0. and 0.<charge<a.Z and np.isfinite(v0)):
        raise ValueError('unphysical charge partition')
    density = (a.Z-charge)/volume
    k = (3*np.pi**2*density)**(1/3)
    mu = k*k/(np.hypot(1.,k/a.c)+1.)
    return Cell(float(radius),v0,charge,density,volume,float(mu),spline)
