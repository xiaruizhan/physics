"""A localized core vacancy in a neutral metal, with a fixed exterior.

Only the absorber responds. Isolated constrained atomic charge differences
stand in for the local static polarization. No edge or detector input.
"""
from dataclasses import dataclass, replace
import numpy as np
from scipy.interpolate import CubicSpline
from . import metal, promotion, rel_atom as ra

HOLES = ('d','half','p','ion')


def _require(x,why):
    if not x:
        raise ValueError(why)


def charge(a,mode):
    """Independently relaxed atom. Valence compensation is not a dipole label."""
    z = a.Z
    _require(mode in HOLES and z in (40,41) and a.converged and a.core_hole==0.,
             'neutral Nb or Zr required')
    n = len(a.r)+1
    if mode=='d':
        state = promotion.solve(z,'4d',intervals=n)
    elif mode=='p':
        state = promotion.p_channel(z,intervals=n)
    elif mode=='ion':
        state = ra.solve(z,intervals=n,core_hole=1.,tol=1.e-10)
    else:
        grid = ra._Grid(z,n,1.e-9,48.,a.c)
        potential,states = ra._initialize(grid,.5,'average')
        for label,f in promotion.DIRECTIONS['4d'].items():
            j,k,occ,seed = states[label]
            states[label] = j,k,occ+.5*f,seed
        state = replace(promotion._iterate(grid,potential,states,1.e-10,80),core_hole=.5)
    _require(np.array_equal(state.r,a.r) and state.c==a.c and state.converged
             and abs(state.charges.sum()-(z-int(mode=='ion')))<1.e-7
             and state.orthogonality_error<1.e-7,'inconsistent central charge')
    return state


def dirichlet(r,delta,R):
    """Spherical Poisson integral of dN/dr with fixed surface potential."""
    r,q = np.asarray(r,float),np.asarray(delta,float)
    _require(r.ndim==1 and len(r)>=4 and q.shape==r.shape and np.isfinite([r,q]).all()
             and (np.diff(r)>0.).all() and 0.<r[0]<R<=r[-1],'invalid radial support')
    count = CubicSpline(r,q,extrapolate=False).antiderivative()
    inv = CubicSpline(r,q/r,extrapolate=False).antiderivative()
    def dq(x):
        return count(x)-count(r[0])
    def phi(x):
        x = np.asarray(x,float)
        _require(((r[0]<=x)&(x<=R)).all(),'outside the absorber')
        return dq(x)/x+inv(R)-inv(x)-dq(R)/R
    phi.dq = dq
    return phi


@dataclass(frozen=True)
class Field:
    radius: float
    charge_change: float
    electrostatic: object
    xc_change: CubicSpline
    host: metal.Cell

    def field(self,x):
        return self.host.field(x)+self.electrostatic(x)+self.xc_change(x)


def central(a,state,host):
    """Reuse the host density except for the changed atom, including XC."""
    r = a.r
    _require(a.converged and state.converged and a.core_hole==0. and state.Z==a.Z
             and state.c==a.c and np.array_equal(state.r,r)
             and state.occupations['1s1/2']==2.-state.core_hole
             and abs(state.charges.sum()-sum(state.occupations.values()))<1.e-7
             and min(abs(state.charges.sum()-a.Z+i) for i in (0,1))<1.e-7,
             'invalid final state')
    _,d,n = metal.lattice(a.Z,5)
    R = host.radius
    _require(abs(.5*d[0]-R)<1.e-10,'different scattering sphere')
    # Grounded electrostatics retains the host boundary value at R.
    potential = dirichlet(r,(state.charges-a.charges)/a.weights,R)
    rho = a.charges/(4*np.pi*r**2*a.weights)
    grid = r[:np.searchsorted(r,R,side='right')+4]
    others = metal.average(grid,d,n,r,rho)
    def xc(density):
        return ra.rlda_xc(density[:len(grid)]+others,a.c)[1]
    delta = xc(state.charges/(4*np.pi*r**2*a.weights))-xc(rho)
    return Field(R,float(potential.dq(R)),potential,
                 CubicSpline(grid,delta,extrapolate=False),host)
