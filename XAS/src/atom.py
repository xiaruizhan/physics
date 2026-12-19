"""Spherical, spin-restricted all-electron atomic initial states in atomic units.

Fixed configurations with optional unneutralized 1s hole, or a one-electron control.
The KS 1s eigenvalue is not a measured K edge. No tabulated potentials are used.
"""
from dataclasses import dataclass

import numpy as np
from scipy.linalg import eigh_tridiagonal


# Each tuple lists occupancies by increasing radial eigenvalue within s, p, d.
# Open subshells are averaged over spin and magnetic quantum numbers.
CONFIGURATIONS = {
    1: ((1,),),
    2: ((2,),),
    8: ((2, 2), (4,)),
    22: ((2, 2, 2, 2), (6, 6), (2,)),
    26: ((2, 2, 2, 2), (6, 6), (6,)),
    29: ((2, 2, 2, 1), (6, 6), (10,)),
    40: ((2, 2, 2, 2, 2), (6, 6, 6), (10, 2)),
    41: ((2, 2, 2, 2, 1), (6, 6, 6), (10, 4)),
    46: ((2, 2, 2, 2), (6, 6, 6), (10, 10)),
}


@dataclass(frozen=True)
class Atom:
    Z: int
    model: str
    r: np.ndarray
    rmax: float
    weights: np.ndarray
    v: np.ndarray
    u1s: np.ndarray
    eps_1s: float
    density: np.ndarray
    occupations: dict[str, float]
    orbitals: dict[str, np.ndarray]
    eigenvalues: dict[str, float]
    total_energy: float
    kinetic: float
    nuclear: float
    coulomb: float
    xc: float
    converged: bool
    iterations: int
    residual: float
    residual_history: tuple[float, ...]
    core_hole: float


def hartree(r, charges):
    """Spherical Hartree potential for radial shell charges including quadrature."""
    r, q = np.asarray(r), np.asarray(charges)
    if (r.ndim != 1 or r.shape != q.shape or not len(r) or r[0] <= 0.
            or not np.all(np.diff(r) > 0) or not np.isfinite(q).all() or not np.isfinite(r).all()):
        raise ValueError('expected positive ordered radii and finite shell charges')
    # sum_{j<=i} q_j/r_i + sum_{j>i} q_j/r_j, counting the diagonal once
    outer = np.cumsum((q/r)[::-1])[::-1]
    return np.cumsum(q)/r + np.r_[outer[1:], 0.]


def local_xc(rho, model='x'):
    """Per-electron XC energy and potential, zero spin polarization, Hartree."""
    rho = np.asarray(rho, dtype=float)
    if not np.isfinite(rho).all() or np.any(rho < 0.):
        raise ValueError('expected nonnegative finite volume density')
    if model == 'bare':
        return np.zeros_like(rho), np.zeros_like(rho)
    vx = -np.cbrt(3./np.pi*rho)
    if model == 'x':
        return .75*vx, vx
    if model != 'lda':
        raise ValueError('unknown atomic functional')
    # VWN V, unpolarized branch. x = sqrt(r_s), v_c = eps_c - x*eps_c_prime/6.
    a, b, c, x0 = .0310907, 3.72744, 12.9352, -.10498
    q = np.sqrt(4*c-b*b)
    ratio = b*x0/(x0*x0+b*x0+c)
    positive = rho > 0.
    x = (3./(4*np.pi))**(1./6.) * rho[positive]**(-1./6.)
    poly = x*x+b*x+c
    angle = 2./q*np.arctan(q/(2*x+b))
    ec = np.zeros_like(rho)
    vc = np.zeros_like(rho)
    ec[positive] = a*(-np.log1p((b*x+c)/(x*x))+b*angle - ratio*(
        -np.log1p(((b+2*x0)*x+c-x0*x0)/(x-x0)**2)+(b+2*x0)*angle))
    vc[positive] = ec[positive] - a/3.*(c-b*x0*x/(x-x0))/poly
    return .75*vx + ec, vx + vc


def _mix(history, potential, delta):
    """Damped Pulay extrapolation of the screened part only, bounded history."""
    history.append((potential, delta))
    if len(history) > 7:
        history.pop(0)
    if len(history) == 1:
        return potential + .35*delta
    # Minimize the residual subject to sum(c)=1 by eliminating the final c.
    differences = np.column_stack([e-delta for _, e in history[:-1]])
    coeff = np.linalg.lstsq(differences, -delta, rcond=1.e-10)[0]
    coeff = np.r_[coeff, 1.-coeff.sum()]
    if np.sum(np.abs(coeff)) > 20.:
        history.clear()
        return potential + .25*delta
    return sum(c*(p+.65*e) for c, (p, e) in zip(coeff, history, strict=True))


def _orbitals(v, r, w, widths, base, off, config):
    orbitals, energies, filling = {}, {}, {}
    radial = np.zeros_like(r)
    kinetic = 0.
    for ell, occ in enumerate(config):
        angular = (.5*ell*(ell+1))/r**2
        diagonal = base + (v+angular)
        _, vec = eigh_tridiagonal(diagonal, off, select='i', select_range=(0, len(occ)-1),
                                  lapack_driver='stebz', tol=1.e-12, check_finite=False)
        for j, count in enumerate(occ):
            label = str(j+ell+1)+'spd'[ell]
            u = vec[:, j]/np.sqrt(w)
            if u[0] < 0.:
                u = -u
            p = w*u**2
            grad = np.diff(np.r_[0., u, 0.])
            t = .5*np.dot(grad/widths, grad)+np.dot(p, angular)
            kinetic += count*t
            radial += count*u**2
            orbitals[label] = u
            filling[label] = count
            # Rayleigh quotient in the same discrete weak form as the eigensolve.
            energies[label] = float(t+np.dot(p, v))
    return radial, orbitals, energies, filling, float(kinetic)


def solve(Z, n=2400, rmax=40., beta=8., model='x', tol=1.e-7, maxiter=120, *, core_hole=0.):
    """Return an Atom, including the last residual when maxiter is exhausted.

    model='x' uses Dirac exchange, 'lda' adds VWN V correlation. 'bare'
    always has just one electron and no self-interaction. v excludes the
    centrifugal potential. The radial weights normalize u = r R.
    core_hole removes charge from the 1s subshell only. Other occupations
    stay fixed, with all orbitals allowed to relax. No electron is promoted.
    """
    for key, value, lower in [('Z', Z, 1), ('n', n, 32), ('maxiter', maxiter, 1)]:
        if (isinstance(value, bool) or not isinstance(value, (int, np.integer))
                or value < lower):
            raise ValueError(f'{key} must be an integer >= {lower}')
    if (model not in ('x', 'lda', 'bare') or (Z not in CONFIGURATIONS and model != 'bare')
            or not np.isfinite([rmax, beta, tol]).all() or min(rmax, beta, tol) <= 0.
            or beta > 20.):
        raise ValueError('unsupported configuration, grid or convergence settings')
    Z = int(Z)
    bare = model == 'bare'
    if (isinstance(core_hole, bool) or core_hole not in (0., .5, 1.)
            or (core_hole and (bare or Z == 1))):
        raise ValueError('1s hole must be 0, 0.5 or 1 and requires a multi-electron atom')
    config = ((1,),) if bare else CONFIGURATIONS[Z]
    if core_hole:
        config = ((2.-float(core_hole), *config[0][1:]), *config[1:])
    grid = rmax*np.expm1(beta*np.arange(n+2)/(n+1))/np.expm1(beta)
    grid[-1] = rmax
    widths = np.diff(grid)
    r = grid[1:-1]
    w = (widths[1:]+widths[:-1])*.5
    base = .5*(1./widths[1:] + 1./widths[:-1])/w
    off = -.5/widths[1:-1]/np.sqrt(w[1:]*w[:-1])
    nucleus = -Z/r
    screened = (np.zeros(n) if bare else (Z-1)*(-np.expm1(-Z**(1./3.)*r))/r)
    history, residuals = [], []
    for iteration in range(1, maxiter+1):
        v = nucleus + screened
        if not np.isfinite(v).all() or not np.isfinite(base).all() or not np.isfinite(off).all():
            raise ValueError('nonfinite tridiagonal operator')
        radial, orbitals, energies, filling, kinetic = _orbitals(v, r, w, widths, base, off, config)
        rho = radial/(4.*np.pi*r**2)
        q = radial*w
        vh = np.zeros(n) if bare else hartree(r, q)
        epsxc, vxc = local_xc(rho, model)
        delta = (vh+vxc)-screened
        residual = float(np.max(np.abs(delta)))
        residuals.append(residual)
        if residual < tol or iteration == maxiter:
            break
        screened = _mix(history, screened, delta)
    nuclear = float(np.dot(nucleus, q))
    coulomb = float(.5*np.dot(q, vh))
    xc = float(np.dot(q, epsxc))
    total = kinetic+nuclear+coulomb+xc
    return Atom(Z, model, r, rmax, w, v, orbitals['1s'], energies['1s'], rho,
                filling, orbitals, energies, total, kinetic, nuclear, coulomb, xc,
                residual < tol, iteration, residual, tuple(residuals), float(core_hole))
