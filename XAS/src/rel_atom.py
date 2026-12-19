"""Self-consistent radial Dirac-Kohn-Sham atom, rest energy subtracted.

Point nucleus, fixed spherical occupations. Large components live at nodes;
small components live at interval midpoints in log radius. Hartree units.
"""
from dataclasses import dataclass
from functools import lru_cache
import numpy as np
from scipy.linalg import solve_banded

from . import atom

NIST_C = 137.0359895  # SRD 141 historical convention, independent of modern eV conversion


def rlda_xc(rho, c=NIST_C):
    """MacDonald-Vosko exchange factors and unpolarized VWN V correlation."""
    rho = np.asarray(rho, dtype=float)
    energy, potential = atom.local_xc(rho, 'lda')
    vx = -np.cbrt(3./np.pi*rho)
    b = -np.pi*vx/c
    mu = np.hypot(1., b)
    inv = np.arcsinh(b)
    # Avoid cancellation and division by zero in low-density tails.
    ok = b > 1.e-3
    t = np.divide(b*mu-inv, b*b, out=np.zeros_like(b), where=ok)
    t = np.where(ok, t, b*(2./3.-b*b/5.))
    s = np.divide(inv, b*mu, out=np.ones_like(b), where=b > 0.)
    return energy-1.125*vx*t*t, potential+1.5*vx*(s-1.)


@dataclass(frozen=True)
class RelAtom:
    Z: int
    core_hole: float
    r: np.ndarray
    v: np.ndarray
    charges: np.ndarray
    occupations: dict
    eigenvalues: dict
    total_energy: float
    coulomb: float
    xc: float
    nuclear: float
    kinetic: float
    converged: bool
    iterations: int
    residual: float
    raw_residual: float
    orthogonality_error: float
    small_component_electrons: float
    midpoints: np.ndarray
    weights: np.ndarray
    mid_weights: np.ndarray
    large: dict[str, np.ndarray]
    small: dict[str, np.ndarray]
    kappa: dict[str, int]
    c: float

    @property
    def large_1s(self):
        return self.large['1s1/2']

    @property
    def small_1s(self):
        return self.small['1s1/2']

    @property
    def eps_1s(self):
        return self.eigenvalues['1s1/2']


class _Grid:
    def __init__(self, z, intervals, rmin, rmax, c):
        if (not isinstance(intervals, int) or intervals < 256 or not 0 < rmin < 1.e-4
                or not 20. <= rmax <= 200. or not 0. < z < c or not np.isfinite(c)):
            raise ValueError('expected subcritical charge and a suitable log grid')
        loggrid = np.linspace(np.log(rmin), np.log(rmax), intervals+1)
        self.z, self.c = z, c
        self.dt = (loggrid[-1]-loggrid[0])/intervals
        self.r = np.exp(loggrid[1:-1])
        self.mid = np.exp(.5*(loggrid[:-1]+loggrid[1:]))
        self.weights = self.r*self.dt
        self.nuclear = -z/self.r
        self.nuclear_mid = -z/self.mid
        self.scale = np.minimum(1., z*self.r)
        self.channels = {}

    def derivative(self, kappa):
        if kappa not in self.channels:
            # D maps sqrt(dt*r)G at nodes to sqrt(dt*r_mid)c(G'+kappa G/r).
            lo = self.c*(-1./self.dt+.5*kappa)/np.sqrt(self.r*self.mid[1:])
            hi = self.c*( 1./self.dt+.5*kappa)/np.sqrt(self.r*self.mid[:-1])
            self.channels[kappa] = lo, hi
        return self.channels[kappa]

    def potentials(self, screened):
        s = np.pad(screened, 1, mode='edge')
        return self.nuclear+screened, self.nuclear_mid+.5*(s[:-1]+s[1:])-2.*self.c**2


def _derivative(lo, hi, p):
    y = np.empty(len(p)+1)
    y[1:] = lo*p
    y[0] = 0.
    y[:-1] += hi*p
    return y


def _shell_charges(p, q):
    # Adjoint of the midpoint interpolation used ONLY for the screening potential.
    charge = p*p+.5*(q[:-1]**2+q[1:]**2)
    charge[0] += .5*q[0]**2
    charge[-1] += .5*q[-1]**2
    return charge


def _bound(grid, potentials, n, kappa, seed):
    """Rayleigh inverse iteration on the whole spinor via a tridiagonal Schur solve."""
    vu, vf = potentials
    lo, hi = grid.derivative(kappa)
    p, q, energy = seed
    # The small bounded shift avoids a singular factorization at convergence.
    for iteration in range(12):
        shift = energy - 1.e-7*max(1., abs(energy))
        inv = 1./(shift-vf)
        diag = (vu-shift)+lo*lo*inv[1:]+hi*hi*inv[:-1]
        off = lo[:-1]*hi[1:]*inv[1:-1]
        tmp = inv*q
        rhs = p+lo*tmp[1:]+hi*tmp[:-1]
        band = np.empty((3, len(p)))
        band[1] = diag
        band[0, 1:] = band[2, :-1] = off
        band[0, 0] = band[2, -1] = 0.
        u = solve_banded((1, 1), band, rhs, overwrite_ab=True,
                         overwrite_b=True, check_finite=False)
        v = (_derivative(lo, hi, u)-q)*inv
        norm = np.sqrt(u@u+v@v)
        if u@p < 0.:
            norm = -norm
        u /= norm
        v /= norm
        change = np.sqrt(np.sum((p-u)**2)+np.sum((q-v)**2))
        p, q = u, v
        energy = float((p*p)@vu+(q*q)@vf + 2.*q@_derivative(lo, hi, p))
        if change < 2.e-10:
            break
    ell = kappa if kappa > 0 else -1-kappa
    reliable = p[np.abs(p) > 1.e-7*np.max(np.abs(p))]
    nodes = np.count_nonzero(np.diff(np.signbit(reliable)))
    if (change > 1.e-7 or not -grid.c**2 < energy < 0. or nodes != n-ell-1):
        raise ArithmeticError(f'wrong branch n={n} kappa={kappa}, nodes={nodes}, '
                              f'E={energy:.7g}, spinor change={change:.3g}')
    return p, q, energy


def point_orbital(z, n, kappa, *, intervals=3200, rmin=1.e-9, rmax=48., c=NIST_C):
    """Bare 1s or 2p orbital, seeded by a nonrelativistic hydrogenic function."""
    if (n, kappa) not in ((1, -1), (2, 1), (2, -2)):
        raise ValueError('expected a 1s or 2p state')
    g = _Grid(z, intervals, rmin, rmax, c)
    p = np.sqrt(g.weights)*g.r**n*np.exp(-z*g.r/n)
    seed = p/np.linalg.norm(p), np.zeros_like(g.mid), -.5*(z/n)**2
    return _bound(g, g.potentials(np.zeros_like(g.r)), n, kappa, seed)[2]


@lru_cache(maxsize=12)
def _starting_atom(z, hole):
    guess = atom.solve(z, n=900, rmax=48., model='lda', core_hole=hole)
    if not guess.converged:
        raise ArithmeticError('nonrelativistic initialization failed')
    return guess


def _initialize(grid, hole, occupation):
    guess = _starting_atom(grid.z, hole)
    screened = np.interp(grid.r, guess.r, guess.v+grid.z/guess.r)
    states = {}
    for label, u in guess.orbitals.items():
        n = int(label[0])
        ell = 'spd'.index(label[-1])
        p = np.interp(grid.r, guess.r, u, right=0.)*np.sqrt(grid.weights)
        p[grid.r < guess.r[0]] *= (grid.r[grid.r < guess.r[0]]/guess.r[0])**(ell+1)
        p /= np.linalg.norm(p)
        occ = guess.occupations[label]
        lower = (occ*ell/(2*ell+1) if occupation == 'average' else min(2*ell, occ))
        for k, count in ((ell, lower), (-ell-1, occ-lower)):
            if count > 0.:
                key = label+f'{2*abs(k)-1}/2'
                states[key] = n, k, count, (p, np.zeros_like(grid.mid), guess.eigenvalues[label])
    return screened, states


def solve(Z, *, intervals=2400, core_hole=0., rmin=1.e-9, rmax=48., c=NIST_C,
          maxiter=80, tol=1.e-8, occupation='average'):
    """Solve a fixed spherical configuration. Tests of the K hole use no compensation."""
    if (Z not in atom.CONFIGURATIONS or not isinstance(Z, int) or isinstance(Z, bool)
            or core_hole not in (0., .5, 1.) or (core_hole and Z == 1)
            or not isinstance(maxiter, int) or maxiter < 1 or not 0. < tol < 1.
            or occupation not in ('average', 'lower_j')):
        raise ValueError('invalid configuration, hole or SCF controls')
    grid = _Grid(Z, intervals, rmin, rmax, c)
    screened, states = _initialize(grid, core_hole, occupation)
    history = []
    for iteration in range(1, maxiter+1):
        potentials = grid.potentials(screened)
        charge = np.zeros_like(grid.r)
        small = nuclear = weighted_sum = ortho = 0.
        updated = {}
        for key, (n, k, occ, seed) in states.items():
            p, q, e = _bound(grid, potentials, n, k, seed)
            for _, other, _, (u, v, _) in updated.values():
                if k == other:
                    ortho = max(ortho, abs(p@u+q@v))
            ortho = max(ortho, abs(p@p+q@q-1.))
            charge += occ*_shell_charges(p, q)
            weighted_sum += occ*e
            nuclear += occ*((p*p)@grid.nuclear+(q*q)@grid.nuclear_mid)
            small += occ*(q@q)
            updated[key] = n, k, occ, (p, q, e)
        states = updated
        rho = charge/(4*np.pi*grid.r**2*grid.weights)
        vh = atom.hartree(grid.r, charge)
        exc, vxc = rlda_xc(rho, c)
        delta = vh+vxc-screened
        residual = float(np.max(grid.scale*np.abs(delta)))
        raw = float(np.max(np.abs(delta)))
        converged = residual < tol and raw < 1.e-8
        if converged or iteration == maxiter:
            break
        # Fit potential residuals in a Coulomb-scaled norm, undo scaling for the next step.
        screened = atom._mix(history, grid.scale*screened, grid.scale*delta)/grid.scale
    coulomb = float(.5*vh@charge)
    xc = float(exc@charge)
    kinetic = float(weighted_sum-nuclear-screened@charge)
    total = float(kinetic+nuclear+coulomb+xc)
    return RelAtom(Z, float(core_hole), grid.r, potentials[0], charge,
                   {name: s[2] for name, s in states.items()},
                   {name: s[3][2] for name, s in states.items()}, total, coulomb,
                   xc, float(nuclear), kinetic, converged, iteration, residual,
                   raw, float(ortho), float(small),
                   grid.mid, grid.weights, grid.mid*grid.dt,
                   {name: s[3][0]/np.sqrt(grid.weights) for name, s in states.items()},
                   {name: s[3][1]/np.sqrt(grid.mid*grid.dt) for name, s in states.items()},
                   {name: s[1] for name, s in states.items()}, float(c))
