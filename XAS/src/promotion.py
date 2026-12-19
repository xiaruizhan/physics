"""Constrained attachment to a K-hole ion, spherical RLDA, Hartree units.

The 4d and 5s occupations model electronic compensation only. Neither is a
dipole-allowed 1s transition of a central-field atom. No experimental input.
"""
import numpy as np
from . import atom, rel_atom as ra


# Fractions of one extra electron for the two j branches of a spherical nl shell.
DIRECTIONS = {'4d': {'4d3/2': .4, '4d5/2': .6}, '5s': {'5s1/2': 1.}}
ALLOWED = {40: ('4d',), 41: ('4d','5s')}


def slope(state, destination):
    """Janak derivative dE/df for the specified compensating occupation."""
    if destination not in ALLOWED.get(state.Z, ()) or state.core_hole != 1.:
        raise ValueError('expected a valid K-hole attachment channel')
    return sum(weight*state.eigenvalues[key] for key, weight in DIRECTIONS[destination].items())


def _iterate(grid, screened, states, tol, maxiter):
    """Self-consistency at fixed occupations. Reuse only the radial primitives."""
    history = []
    for it in range(1, maxiter+1):
        potentials = grid.potentials(screened)
        charge = np.zeros_like(grid.r)
        nuclear = small = eigsum = orth = 0.
        current = {}
        for key, (n, k, occ, seed) in states.items():
            p, q, eps = ra._bound(grid, potentials, n, k, seed)
            for _, j, _, (u, v, _) in current.values():
                if j == k:
                    orth = max(orth, abs(p@u + q@v))
            orth = max(orth, abs(p@p + q@q - 1.))
            charge += occ*ra._shell_charges(p, q)
            nuclear += occ*((p*p)@grid.nuclear + (q*q)@grid.nuclear_mid)
            small += occ*(q@q)
            eigsum += occ*eps
            current[key] = n, k, occ, (p, q, eps)
        states = current
        rho = charge/(4*np.pi*grid.r**2*grid.weights)
        vh = atom.hartree(grid.r, charge)
        exc, vxc = ra.rlda_xc(rho, grid.c)
        delta = vh+vxc-screened
        residual = float(np.max(grid.scale*abs(delta)))
        raw = float(np.max(abs(delta)))
        if residual < tol and raw < 1.e-8:
            break
        screened = atom._mix(history, grid.scale*screened, grid.scale*delta)/grid.scale
    else:
        raise ArithmeticError(f'constrained SCF failed after {maxiter} steps, residual {raw}')
    kinetic = float(eigsum - nuclear - screened@charge)
    coulomb, xc = float(.5*vh@charge), float(exc@charge)
    midweights = grid.mid*grid.dt
    return ra.RelAtom(
        Z=grid.z, core_hole=1., r=grid.r, v=potentials[0], charges=charge,
        occupations={name:s[2] for name,s in states.items()},
        eigenvalues={name:s[3][2] for name,s in states.items()},
        total_energy=float(kinetic+nuclear+coulomb+xc), coulomb=coulomb,
        xc=xc, nuclear=float(nuclear), kinetic=kinetic, converged=True, iterations=it,
        residual=residual, raw_residual=raw, orthogonality_error=float(orth),
        small_component_electrons=float(small), midpoints=grid.mid, weights=grid.weights,
        mid_weights=midweights, large={k:s[3][0]/np.sqrt(grid.weights) for k,s in states.items()},
        small={k:s[3][1]/np.sqrt(midweights) for k,s in states.items()},
        kappa={k:s[1] for k,s in states.items()}, c=grid.c)


def solve(z, destination, fraction=1., *, intervals=2400, rmin=1.e-9, rmax=48.,
          tol=1.e-10, maxiter=80):
    """Return a RelAtom with a fixed 1s hole and Z-1+fraction electrons.

    The returned potential omits rest mass and angular terms. The result is
    a constrained stationary solution, not an allowed final photoelectron.
    """
    if (type(z) is not int or destination not in ALLOWED.get(z, ())
            or isinstance(fraction, bool) or not 0. <= fraction <= 1.
            or type(maxiter) is not int or maxiter < 1 or not 0. < tol < 1.):
        raise ValueError('invalid compensating shell, occupation, or SCF controls')
    grid = ra._Grid(z, intervals, rmin, rmax, ra.NIST_C)
    screened, states = ra._initialize(grid, 1., 'average')
    for key, weight in DIRECTIONS[destination].items():
        n, k, occ, seed = states[key]
        value = occ+float(fraction)*weight
        if value > 2*abs(k):
            raise ValueError('Pauli occupancy exceeded')
        states[key] = n, k, value, seed
    result = _iterate(grid, screened, states, tol, maxiter)
    if not (abs(result.charges.sum()-(z-1+fraction)) < 1.e-7
            and result.orthogonality_error < 1.e-7 and result.occupations['1s1/2'] == 1.):
        raise ArithmeticError('wrong electron number or nonorthogonal spinors')
    return result


def energy_from_spinors(a):
    """Reconstruct the total independently of eigenvalue sums and potential shifts.

    The radial kinetic term is evaluated in unweighted log-grid spinors. Evaluate
    Hartree energy from enclosed charge with the half-diagonal convention.
    """
    h = a.weights[0]/a.r[0]
    kinetic = nuclear = 0.
    charge = np.zeros_like(a.r)
    for label, occ in a.occupations.items():
        G, F = a.large[label], a.small[label]
        u = np.pad(G, 1)
        d = np.diff(u)/h+.5*a.kappa[label]*(u[:-1]+u[1:])
        kinetic += 2.*occ*a.c*(h*(F@d) - a.c*(F**2@a.mid_weights))
        nuclear -= a.Z*occ*h*(G@G+F@F)
        g, f = G**2*a.weights, F**2*a.mid_weights
        g += .5*(f[1:]+f[:-1])
        g[0] += .5*f[0]
        g[-1] += .5*f[-1]
        charge += occ*g
    coulomb = (charge/a.r)@(np.cumsum(charge)-.5*charge)
    xc = charge@ra.rlda_xc(charge/(4*np.pi*a.r**2*a.weights),a.c)[0]
    return float(kinetic+nuclear+coulomb+xc)


def frozen_energy(charged, destination):
    """Add an electron but hold all charged-ion spinors fixed. Return E in Eh."""
    from dataclasses import replace
    is_p = destination == '5p' and all(k in charged.occupations for k in P_WEIGHTS)
    if (charged.core_hole != 1. or (not is_p and destination not in ALLOWED.get(charged.Z, ()))
            or abs(sum(charged.occupations.values())-(charged.Z-1.)) > 1.e-8):
        raise ValueError('expected the one-electron deficient K-hole ion')
    occ = charged.occupations.copy()
    for key, weight in (P_WEIGHTS if is_p else DIRECTIONS[destination]).items():
        occ[key] += weight
        if occ[key] > 2*abs(charged.kappa[key]):
            raise ValueError('Pauli occupancy exceeded')
    # Only occupations and spinors/grid are used by energy_from_spinors.
    return energy_from_spinors(replace(charged, occupations=occ))


P_WEIGHTS = {'5p1/2': 1./3., '5p3/2': 2./3.}


def _p_seed(grid):
    """Fourth l=1 radial bound mode as a nonrelativistic seed only."""
    from scipy.linalg import eigh_tridiagonal
    a = ra._starting_atom(grid.z,1.)
    r, w = a.r, a.weights
    h = np.diff(np.r_[0.,r,a.rmax])
    diag = .5*(1./h[:-1]+1./h[1:])/w+a.v+1./r**2
    off = -.5/h[1:-1]/np.sqrt(w[1:]*w[:-1])
    eps, vec = eigh_tridiagonal(diag,off,select='i',select_range=(3,3),
                                lapack_driver='stebz',tol=1.e-12)
    if not eps[0] < 0.:
        raise ArithmeticError('no 5p ionic seed')
    u = np.interp(grid.r,r,vec[:,0]/np.sqrt(w),right=0.)
    u[grid.r<r[0]] *= (grid.r[grid.r<r[0]]/r[0])**2
    p = u*np.sqrt(grid.weights)
    return p/np.linalg.norm(p), np.zeros_like(grid.mid), float(eps[0])


def p_channel(z, fraction=1., *, intervals=2400, rmin=1.e-9, rmax=48., tol=1.e-10, maxiter=80):
    """Additional stationary 5p-occupation control, not an XAS intensity."""
    if (type(z) is not int or z not in ALLOWED or isinstance(fraction,bool)
            or not 0. <= fraction <= 1. or type(maxiter) is not int or maxiter<1 or not 0.<tol<1.):
        raise ValueError('invalid 5p control or SCF settings')
    grid = ra._Grid(z,intervals,rmin,rmax,ra.NIST_C)
    screened,states = ra._initialize(grid,1.,'average')
    seed = _p_seed(grid)
    for label,k in [('5p1/2',1),('5p3/2',-2)]:
        states[label] = 5,k,P_WEIGHTS[label]*float(fraction),seed
    a = _iterate(grid,screened,states,tol,maxiter)
    if not (abs(a.charges.sum()-(z-1+fraction))<1.e-7 and a.orthogonality_error<1.e-7
            and all(a.eigenvalues['4'+label[1:]] < a.eigenvalues[label] < 0. for label in P_WEIGHTS)):
        raise ArithmeticError('5p solution on wrong branch')
    return a


def p_radial_squared(a):
    """Same-field radial factors only, in a0^2, with no angular or occupancy factor."""
    if not all(label in a.eigenvalues for label in P_WEIGHTS):
        raise ValueError('no 5p spinor in this field')
    return {label: float((a.large_1s*a.r*a.weights)@a.large[label]
                        +(a.small_1s*a.midpoints*a.mid_weights)@a.small[label])**2
            for label in P_WEIGHTS}
