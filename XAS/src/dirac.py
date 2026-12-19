"""1s radial Dirac equation for a frozen spherical, point-nuclear potential."""
import numpy as np
from scipy.integrate import solve_bvp
from scipy.interpolate import CubicSpline
from .continuum import ALPHA

C = 1/ALPHA


def point_energy(z, c=C):
    if not 0<z<c or not np.isfinite(c):
        raise ValueError('subcritical attractive point charge required')
    return -z*z/(1+np.sqrt(1-(z/c)**2))


def core_energy(a, *, c=C, match=1., extent=32., tol=1.e-8):
    """Solve for the nodeless large-component phase and rest-subtracted eigenvalue.

    Log radius, x=log(r). y=c*atan(Q/P). Collocation imposes both end conditions.
    The mesh regions meet at r=match/Z. No shot from one end is assumed stable.
    """
    z = a.Z
    point_energy(z,c)
    if (not a.converged or not np.isfinite([extent,match,tol]).all() or
            not .1<match<extent or not 16<=extent<=z*a.r[-1] or not 0<tol<1.e-3):
        raise ValueError('converged potential and resolvable domain required')
    screened = CubicSpline(a.r,a.v+z/a.r)
    x = np.log(np.r_[np.geomspace(1.e-9,match,81)[:-1],np.geomspace(match,extent,121)]/z)
    gamma = np.sqrt(1-(z/c)**2)
    inner = c*np.arctan(-z/c/(1+gamma))
    def ode(x,y,p):
        r = np.exp(x)
        phi = y/c
        return -c*np.sin(2*phi)-z-r*(p[0]-screened(r)+2*(c*np.sin(phi))**2)
    def bc(left,right,p):
        if not -2*c*c<p[0]<0:
            raise ValueError('outside the gap of the Dirac operator')
        outer = -c*np.arctan(np.sqrt(-p[0]/(2*c*c+p[0])))
        return np.array([left[0]-inner,right[0]-outer])
    answer=solve_bvp(ode,bc,x,np.full((1,x.size),inner),p=np.array([a.eps_1s]),
                     tol=tol,max_nodes=20000)
    if (not answer.success or not np.all(abs(answer.y)<c*np.pi/2) or
            not -2*c*c<answer.p[0]<0):
        raise ValueError('failed to resolve a nodeless core solution')
    return float(answer.p[0])
