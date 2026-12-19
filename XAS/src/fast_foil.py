"""An alternative implementation of the isolated-atom RLDA E1 calculation.

The native library has no species data and no persistent state. Every call
starts from an analytic screening guess, solves both grids and evaluates all
K points. A coarse spinor is used only to initialize the fine-grid solve.
"""
import ctypes as ct
import os
from pathlib import Path
import subprocess
import sys

import numpy as np
from scipy.interpolate import CubicSpline
from scipy.special import spherical_jn, spherical_yn

from . import atom, rel_atom, spinor
from .atomic_photo import ALPHA, BOHR_M, HARTREE_EV
from .hydrogen import HARTREE_TO_EV

ROOT = Path(__file__).resolve().parents[1]
K = "1s1/2"
FLAGS = ["-std=c++17", "-O3", "-fno-fast-math", "-ffp-contract=off", "-fPIC",
         "-dynamiclib" if sys.platform == "darwin" else "-shared"]


def scratch():
    work = ROOT.parent.parent/"studies"/"fast"
    return work if work.is_dir() else None


def compile_libraries(folder):
    """Use exactly the same compiler and floating point flags for both paths."""
    result = {}
    for name, source in (("baseline", "spinor.cpp"), ("fast", "fast_foil.cpp")):
        out = Path(folder)/(name + (".dylib" if sys.platform == "darwin" else ".so"))
        subprocess.run([os.environ.get("CXX", "c++"), *FLAGS, str(ROOT/"native"/source),
                        "-o", str(out)], check=True, env=dict(os.environ, TMPDIR=str(folder)))
        result[name] = out
    return result


def load_library(path, *, fast):
    lib = ct.CDLL(str(path))
    arr = np.ctypeslib.ndpointer(dtype=np.float64, ndim=1, flags=("C_CONTIGUOUS", "ALIGNED"))
    size, real = ct.c_size_t, ct.c_double
    if fast:
        lib.fast_bound.argtypes = [size, arr, arr, arr, arr, arr, arr, arr, arr, size]
        lib.fast_bound.restype = ct.c_int
        lib.fast_radial.argtypes = [arr, size, arr, size, real, ct.c_int, arr, size, real, arr, size]
        lib.fast_radial.restype = ct.c_int
    else:
        lib.xas_spinor_v1.argtypes = [arr, size, real, arr, size, real, real, arr, size]
        lib.xas_spinor_v1.restype = ct.c_int
    return lib


def bound(lib, grid, potentials, n, kappa, seed):
    """Solve the original staggered-grid Dirac equations with a pivoted Schur step."""
    vu, vf = potentials
    lo, hi = grid.derivative(kappa)
    p, q, e = seed
    m = grid.r.size
    if any(v.shape != (m,) for v in (p, vu, lo, hi)) or any(v.shape != (m+1,) for v in (q, vf)):
        raise ValueError("invalid staggered-grid dimension")
    p, q, en = p.copy(), q.copy(), np.array([e], dtype=float)
    work = np.empty(6*(m+1))
    status = lib.fast_bound(m, vu, vf, lo, hi, p, q, en, work, work.size)
    reliable = p[np.abs(p) > 1.e-7*np.max(np.abs(p))]
    nodes = np.count_nonzero(np.diff(np.signbit(reliable)))
    if status or nodes != n-spinor.ell(kappa)-1 or not -grid.c**2 < en[0] < 0.:
        raise ArithmeticError(f"unconverged or wrong spinor branch {n}, {kappa}, status {status}")
    return p, q, float(en[0])


def _initial(g, hole, coarse):
    states = {}
    if coarse is None:
        # This low-cost nonrelativistic solve is an initial guess only.
        guess = atom.solve(g.z, n=400, rmax=48., model="lda", tol=1.e-4, core_hole=hole)
        if not guess.converged:
            raise ArithmeticError("failed auxiliary nonrelativistic solve")
        screened = np.interp(g.r, guess.r, guess.v+g.z/guess.r)
        for label, u in guess.orbitals.items():
            n, ell = int(label[0]), "spd".index(label[-1])
            p = np.interp(g.r, guess.r, u, right=0.)*np.sqrt(g.weights)
            below = g.r < guess.r[0]
            p[below] *= (g.r[below]/guess.r[0])**(ell+1)
            p /= np.linalg.norm(p)
            occ = guess.occupations[label]
            lower = occ*ell/(2*ell+1)
            for k, population in ((ell, lower), (-ell-1, occ-lower)):
                if population > 0.:
                    key = label+f"{2*abs(k)-1}/2"
                    states[key] = n, k, population, (p, np.zeros_like(g.mid), guess.eigenvalues[label])
        return screened, states
    if not coarse.converged or coarse.Z != g.z or coarse.core_hole != hole:
        raise ValueError("wrong continuation state")
    screened = np.interp(g.r, coarse.r, coarse.v+g.z/coarse.r)
    for label, pop in coarse.occupations.items():
        p = np.interp(g.r, coarse.r, coarse.large[label])*np.sqrt(g.weights)
        q = np.interp(g.mid, coarse.midpoints, coarse.small[label])*np.sqrt(g.mid*g.dt)
        norm = np.sqrt(p@p+q@q)
        states[label] = (int(label[0]), coarse.kappa[label], pop,
                         (p/norm, q/norm, coarse.eigenvalues[label]))
    return screened, states


def solve(lib, z, *, intervals, hole=0., coarse=None):
    """Same final tolerances, occupation, potential and energy as rel_atom.solve."""
    if z not in atom.CONFIGURATIONS or hole not in (0., 1.) or (hole and z == 1):
        raise ValueError("invalid atom")
    g = rel_atom._Grid(z, intervals, 1.e-9, 48., rel_atom.NIST_C)
    screened, states = _initial(g, hole, coarse)
    history = []
    for iteration in range(1, 81):
        potentials = g.potentials(screened)
        charge = np.zeros_like(g.r)
        small = weighted = nuclear = ortho = 0.
        updated = {}
        for key, (n, k, occ, seed) in states.items():
            p, q, e = bound(lib, g, potentials, n, k, seed)
            for _, other, _, (u, v, _) in updated.values():
                if k == other:
                    ortho = max(ortho, abs(p@u+q@v))
            ortho = max(ortho, abs(p@p+q@q-1.))
            charge += occ*rel_atom._shell_charges(p, q)
            weighted += occ*e
            nuclear += occ*((p*p)@g.nuclear + (q*q)@g.nuclear_mid)
            small += occ*(q@q)
            updated[key] = n, k, occ, (p, q, e)
        states = updated
        vh = atom.hartree(g.r, charge)
        exc, vxc = rel_atom.rlda_xc(charge/(4*np.pi*g.r**2*g.weights), g.c)
        delta = vh+vxc-screened
        residual = float(np.max(g.scale*np.abs(delta)))
        raw = float(np.max(np.abs(delta)))
        if residual < 1.e-10 and raw < 1.e-8:
            break
        screened = atom._mix(history, g.scale*screened, g.scale*delta)/g.scale
    else:
        raise ArithmeticError("SCF did not converge")
    if abs(charge.sum()-(z-hole)) > 1.e-7 or ortho > 1.e-7:
        raise ArithmeticError("charge or normalization check failed")
    coulomb = float(.5*vh@charge)
    xc = float(exc@charge)
    kinetic = float(weighted - nuclear - screened@charge)
    total = float(kinetic+nuclear+coulomb+xc)
    return rel_atom.RelAtom(z, hole, g.r, potentials[0], charge,
                            {j: s[2] for j, s in states.items()},
                            {j: s[3][2] for j, s in states.items()},
                            total, coulomb, xc, float(nuclear), kinetic, True, iteration,
                            residual, raw, float(ortho), float(small), g.mid, g.weights, g.mid*g.dt,
                            {j: s[3][0]/np.sqrt(g.weights) for j, s in states.items()},
                            {j: s[3][1]/np.sqrt(g.mid*g.dt) for j, s in states.items()},
                            {j: s[1] for j, s in states.items()}, g.c)


def threshold(lib, z):
    levels = {}
    iterations = {}
    coarse = {}
    for n in (2400, 4800):
        a = solve(lib, z, intervals=n, coarse=coarse.get(0))
        b = solve(lib, z, intervals=n, hole=1., coarse=coarse.get(1))
        if n == 2400:
            coarse = {0: a, 1: b}
        levels[str(n)] = (b.total_energy-a.total_energy)*HARTREE_TO_EV
        iterations[str(n)] = [a.iterations, b.iterations]
    onset = (4*levels["4800"]-levels["2400"])/3
    if not np.isfinite(onset) or onset <= 0.:
        raise ArithmeticError("invalid K threshold")
    return coarse[0], onset, levels, iterations


def _mesh(a, maximum):
    k = np.sqrt(maximum*(2+maximum/a.c**2))
    r = spinor.radius_mesh(1.e-7, 46., k, 1.)
    nodes = spinor.gaussian_nodes(r)
    ir = 1./nodes
    v = CubicSpline(a.r, a.r*a.v, extrapolate=False)(nodes)*ir
    if abs(r[-1]*v[-1, -1]) > 1.e-4 or not np.isfinite(v).all():
        raise ArithmeticError("exterior field check failed")
    return nodes, np.column_stack((np.diff(r), ir, -v/a.c)).ravel()


def _contribution(lib, a, name, nodes, cells, energies):
    p = CubicSpline(a.r, a.large[name], extrapolate=False)(nodes)
    q = CubicSpline(a.midpoints, a.small[name], extrapolate=False)(nodes)
    if np.max(np.abs([p[-1], q[-1]])) > 1.e-6:
        raise ArithmeticError("source extends beyond boundary")
    source = np.empty((len(nodes), 2, 2))
    source[..., 0] = nodes*p
    source[..., 1] = nodes*q
    source = source.ravel()
    e = np.ascontiguousarray(energies)
    c, z = a.c, a.Z
    k = np.sqrt(e*(2+e/c**2))
    x = 46.*k
    out = np.empty(3*e.size)
    contribution = np.zeros_like(e)
    for channel, weight in spinor.branches(a.kappa[name]):
        gamma = np.sqrt(channel*channel - (z/c)**2)
        seed = c*(gamma+channel)/z if channel > 0 else -z/(c*(gamma-channel))
        status = lib.fast_radial(cells, cells.size, source, source.size,
                                 c, channel, e, e.size, seed, out, out.size)
        if status:
            raise ArithmeticError(f"radial failure {status}")
        big, small, dipole = out.reshape(-1, 3).T
        slope = ((2*c+e/c)*small-channel*big/46.)/k
        l = spinor.ell(channel)
        j, y = spherical_jn(l, x), spherical_yn(l, x)
        dj = j + x*spherical_jn(l, x, derivative=True)
        dy = y + x*spherical_yn(l, x, derivative=True)
        amp = np.hypot(big*dy-slope*x*y, slope*x*j-big*dj)
        if np.any(amp <= 0.) or not np.isfinite(amp).all():
            raise ArithmeticError("invalid matching amplitude")
        contribution += weight*(dipole/amp)**2
    return contribution*(2+e/c**2)/(np.pi*k)*(4*np.pi**2/3*ALPHA*BOHR_M**2/1.e-22*a.occupations[name])


def outer(lib, a, photons):
    """All non-K channels share the mesh of the fastest electron in this call."""
    x = np.asarray(photons, dtype=float)
    names = [key for key in a.occupations if key != K]
    if (not a.converged or a.core_hole or not names or x.ndim != 1 or not x.size or
            not np.isfinite(x).all() or x.min() <= max(-HARTREE_EV*a.eigenvalues[k] for k in names)):
        raise ValueError("non-K interpolation cannot cross a threshold")
    w = x/HARTREE_EV
    nodes, cells = _mesh(a, w.max()+max(a.eigenvalues[k] for k in names))
    return w*sum(_contribution(lib, a, key, nodes, cells, w+a.eigenvalues[key]) for key in names)


def partial_k(lib, a, photons, onset):
    x = np.asarray(photons, dtype=float)
    mask = x > onset
    out = np.zeros_like(x)
    if mask.any():
        e = (x[mask]-onset)/HARTREE_EV
        nodes, cells = _mesh(a, e.max())
        out[mask] = _contribution(lib, a, K, nodes, cells, e)*(x[mask]/HARTREE_EV)
    return out


def sections(lib, z, window, photons):
    """One query, no interpolation of the K channel, no saved species data."""
    x = np.asarray(photons, dtype=float)
    lo, hi = window
    if (x.ndim != 1 or not x.size or not 0. < lo < hi or
            not np.all((x >= lo) & (x <= hi))):
        raise ValueError("invalid photon energies")
    a, onset, levels, iterations = threshold(lib, z)
    # One propagation batch. Only the eight fit samples enter the coefficients.
    nodes = .5*(lo+hi) + .5*(hi-lo)*np.cos(np.pi*(np.arange(8)+.5)/8)
    checks = np.linspace(lo, hi, 11)
    all_outer = outer(lib, a, np.r_[nodes, checks])
    poly = np.polynomial.Chebyshev.fit(nodes, all_outer[:8], 7, domain=window)
    err = float(np.max(np.abs(poly(checks)/all_outer[8:] - 1.)))
    if not err < 1.e-4 or not np.all(poly(x) > 0):
        raise ValueError("non-K interpolation failed")
    k = partial_k(lib, a, x, onset)
    if not np.isfinite(k).all() or not np.all(k >= 0):
        raise ValueError("invalid K contribution")
    return k+poly(x), dict(delta_scf_grid_eV=levels, delta_scf_eV=onset,
                           non_K_interpolation_max_relative_error={"near_edge": err},
                           occupied_subshells=sorted(a.occupations), scf_iterations=iterations)
