"""Nonrelativistic Coulomb-continuum test for hydrogen. All energies in Hartree."""
import numpy as np

ALPHA = 7.2973525643e-3
BOHR_M = 5.29177210544e-11


def _wave_numbers(k):
    k = np.asarray(k, dtype=float)
    if k.ndim != 1 or not k.size or np.any(k < 0) or not np.isfinite(k).all():
        raise ValueError('non-empty vector of nonnegative photoelectron momenta required')
    return k


def _factor(k):
    with np.errstate(divide='ignore'):
        return -np.expm1(-2*np.pi/k)


def stobbe(k):
    """Analytical continuum df/dE including the right limit at threshold."""
    k = _wave_numbers(k)
    angle = np.divide(np.arctan(k), k, out=np.ones_like(k), where=k!=0)
    return (256/3)*np.exp(-4*angle)/((1+k*k)**4*_factor(k))


def _regular(r, k):
    # Energy-normalized regular l=1 wave. Include the analytic k -> 0 limit.
    c = 2/3*np.sqrt((1+k*k)/_factor(k))
    prev, cur, wave = 0., c, c
    for n in range(1,16):
        prev, cur = cur, -(2*cur+k*k*prev)/(n*(n+3))
        wave = wave+cur*r**n
    return r*r*wave


def continuum(k, *, radius=32., steps=3200):
    """Propagate the regular solution, integrate the z dipole and return df/dE.

    The origin fixes the continuum normalization. The integration endpoint only
    truncates the exponentially small source, never the outgoing electron.
    Memory use is linear in the number of requested momenta.
    """
    k = _wave_numbers(k)
    if not (isinstance(steps,int) and steps>=8 and not steps%2 and
            np.isfinite(radius) and radius>0 and radius/steps*max(1.,k.max())<=.4):
        raise ValueError('even mesh and resolved origin / wavelength required')
    h = radius/steps
    k2 = k*k
    def g(r):
        return 2/r**2-2/r-k2

    # Composite Simpson quadrature with Numerov propagation of q=(1-h²g/12)u.
    r = h*np.arange(steps+1)
    source = 2*r*r*np.exp(-r)
    source[1:-1:2] *= 4
    source[2:-1:2] *= 2
    u1, u = _regular(h,k), _regular(2*h,k)
    moment = u1*source[1]+u*source[2]
    last = (1-h*h*g(h)/12)*u1
    q = (1-h*h*g(2*h)/12)*u
    for i in range(3,steps+1):
        last,q = q, 2*q-last+h*h*g(r[i-1])*u
        u = q/(1-h*h*g(r[i])/12)
        moment += u*source[i]
    return (1+k2)*(moment*h/3)**2/3


def cross_section(density):
    """Atomic photoabsorption cross section in Mb (1 Mb = 10^-22 m²)."""
    return 2*np.pi**2*ALPHA*BOHR_M**2*density/1e-22


def sum_rule():
    """Independent analytic check, no box states. Truncate n at 100000."""
    n = np.arange(2.,100001.)
    log_ratio = (2*n-4)*np.log1p(-1/n) - (2*n+4)*np.log1p(1/n)
    discrete = np.sum((256/3)*np.exp(log_ratio)/n**3)
    x,w = np.polynomial.legendre.leggauss(96)
    k = (1+x)/(1-x)
    free = w@(stobbe(k)*k*2/(1-x)**2)
    return float(discrete),float(free)
