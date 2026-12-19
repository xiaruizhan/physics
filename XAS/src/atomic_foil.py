"""Independent-orbital RLDA E1 photoabsorption. No experimental intensities."""
import numpy as np
from numpy.polynomial.chebyshev import Chebyshev

from .hydrogen import HARTREE_TO_EV
from . import rel_atom, spinor

K = "1s1/2"


def _require(ok, reason):
    if not ok:
        raise ValueError(reason)


def _interpolate(fn, window, x):
    """Interpolate the smooth sum of non-K shells only, separately in each window."""
    lo, hi = window
    _require(np.all((x >= lo) & (x <= hi)), "outside non-K interpolation support")
    nodes = .5 * (lo + hi) + .5 * (hi - lo) * np.cos(np.pi * (np.arange(8) + .5) / 8)
    values = fn(nodes)
    _require(np.all(values > 0) and np.isfinite(values).all(), "invalid non-K samples")
    curve = Chebyshev.fit(nodes, values, 7, domain=window)
    check = np.linspace(lo, hi, 11)
    truth = fn(check)
    _require(np.all(truth > 0) and np.isfinite(truth).all(), "invalid non-K check")
    err = float(np.max(np.abs(curve(check) / truth - 1)))
    pred = curve(x)
    _require(err < 1.e-4 and np.all(pred > 0) and np.isfinite(pred).all(),
             "non-K interpolation rejected")
    return pred, err


def threshold_scf(z):
    deltas = {}
    for n in (2400, 4800):
        a = rel_atom.solve(z, intervals=n, tol=1.e-10)
        ion = rel_atom.solve(z, intervals=n, core_hole=1., tol=1.e-10)
        for state, count in ((a, z), (ion, z - 1)):
            _require(state.converged and state.Z == z
                     and abs(sum(state.occupations.values()) - count) < 1.e-10
                     and abs(state.charges.sum() - count) < 1.e-7, "invalid self-consistent atom")
        deltas[str(n)] = float((ion.total_energy - a.total_energy) * HARTREE_TO_EV)
        if n == 2400:
            neutral = a
    threshold = (4 * deltas["4800"] - deltas["2400"]) / 3
    _require(np.isfinite(threshold) and threshold > 0, "invalid K threshold")
    return neutral, threshold, deltas


def sections_e1(z, windows, energies):
    _require(set(windows) == set(energies) and windows, "missing energy window")
    atom, threshold, deltas = threshold_scf(z)
    outer = set(atom.occupations) - {K}
    _require(outer and atom.occupations[K] == 2.
             and all(0 < -atom.eigenvalues[k] * HARTREE_TO_EV < min(window[0] for window in windows.values()) for k in outer),
             "non-K threshold in interpolation region")
    sections, errors = {}, {}
    with spinor.build_kernel() as lib:
        def background(x):
            shells = spinor.outer_shells(lib, atom, x)
            _require(set(shells) == outer and all(np.isfinite(v).all() and np.all(v >= 0)
                                                    for v in shells.values()), "missing or invalid shell")
            return sum(shells.values())

        for name, energy in energies.items():
            other, errors[name] = _interpolate(background, windows[name], energy)
            k = spinor.partial(lib, atom, K, energy, threshold)
            _require(np.isfinite(k).all() and np.all(k >= 0) and np.all(k[energy <= threshold] == 0),
                     "invalid K channel")
            sections[name] = k + other
    return sections, {
        "delta_scf_grid_eV": deltas, "delta_scf_eV": threshold,
        "non_K_interpolation_max_relative_error": errors,
        "occupied_subshells": sorted(atom.occupations),
    }
