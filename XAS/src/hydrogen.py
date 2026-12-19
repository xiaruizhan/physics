"""Hydrogenic 1s X-ray absorption benchmark.

This module is an isolated numerical reference, not a material model.  It
solves the radial Coulomb Hamiltonian in atomic units on a finite box and
compares the result with exact hydrogenic energies and the Lyman-alpha
oscillator strength.  Positive-energy box eigenstates are pseudostates.  They
are useful for testing a retarded pole Green response, but they are not a
continuum normalization and must not be interpreted as a material spectrum.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Iterable

import numpy as np

HARTREE_TO_EV = 27.211386245981  # CODATA 2022


def _positive_float(value: float, name: str) -> float:
    value = float(value)
    if not np.isfinite(value) or value <= 0.0:
        raise ValueError(f"{name} must be a finite positive number")
    return value


def _positive_int(value: int, name: str, minimum: int = 2) -> int:
    if isinstance(value, bool) or int(value) != value or int(value) < minimum:
        raise ValueError(f"{name} must be an integer >= {minimum}")
    return int(value)


def analytic_energy(n: int, z: float = 1.0) -> float:
    """Exact non-relativistic hydrogenic energy in Hartree."""
    if isinstance(n, bool) or int(n) != n or int(n) < 1:
        raise ValueError("n must be a positive integer")
    z = _positive_float(z, "z")
    return -z * z / (2.0 * int(n) * int(n))


def oscillator_strength_from_dipole(delta_energy: float, dipole: float,
                                    polarization: str = "isotropic") -> float:
    """Oscillator strength in atomic units with an explicit convention.

    ``polarization='z'`` uses f_z = 2 ΔE |<f|z|i>|² for one fixed photon
    polarization.  ``polarization='isotropic'`` uses the common orientational
    average f = (2/3) ΔE |<f|r|i>|².  For the hydrogen 1s→2p manifold, the
    z-polarized 2p(m=0) value equals the isotropic strength summed over the
    three degenerate m states.
    """
    delta_energy = float(delta_energy)
    dipole = float(dipole)
    if not np.isfinite(delta_energy) or delta_energy <= 0.0:
        raise ValueError("delta_energy must be finite and positive")
    if not np.isfinite(dipole):
        raise ValueError("dipole must be finite")
    if polarization == "z":
        factor = 2.0
    elif polarization == "isotropic":
        factor = 2.0 / 3.0
    else:
        raise ValueError("polarization must be 'z' or 'isotropic'")
    return factor * delta_energy * dipole * dipole


def analytic_1s_2p(z: float = 1.0) -> dict[str, float]:
    """Exact 1s to 2p line data for a hydrogenic ion.

    The radial integral is ``256/(81*sqrt(6)*Z)``.  The z component for the
    m=0 state is that radial integral divided by ``sqrt(3)``.  The reported
    total line strength is the isotropic oscillator strength summed over the
    three degenerate 2p magnetic substates.
    """
    z = _positive_float(z, "z")
    e1 = analytic_energy(1, z)
    e2 = analytic_energy(2, z)
    delta = e2 - e1
    radial = 256.0 / (81.0 * np.sqrt(6.0) * z)
    dipole_z = radial / np.sqrt(3.0)
    single_m = oscillator_strength_from_dipole(delta, dipole_z, "isotropic")
    total = 3.0 * single_m
    return {
        "z": z,
        "energy_1s": e1,
        "energy_2p": e2,
        "transition_energy": delta,
        "transition_energy_ev": delta * HARTREE_TO_EV,
        "radial_dipole": radial,
        "dipole_z": dipole_z,
        "oscillator_strength_z": oscillator_strength_from_dipole(delta, dipole_z, "z"),
        "oscillator_strength_single_m": single_m,
        "oscillator_strength_total": total,
    }


def radial_hamiltonian(l: int, z: float, rmax: float, n_points: int) -> tuple[np.ndarray, np.ndarray, float]:
    """Build the radial finite-difference Hamiltonian in the u(r)=rR(r) form.

    Atomic units are used.  Dirichlet boundaries are imposed at r=0 and at
    r=rmax.  The interior grid has ``n_points`` sites and spacing
    ``dr=rmax/(n_points+1)``.  The centrifugal term is kept explicitly and the
    Coulomb singularity is sampled only at positive grid points.
    """
    if isinstance(l, bool) or int(l) != l or int(l) < 0:
        raise ValueError("l must be a non-negative integer")
    z = _positive_float(z, "z")
    rmax = _positive_float(rmax, "rmax")
    n_points = _positive_int(n_points, "n_points", 8)
    dr = rmax / (n_points + 1)
    r = dr * np.arange(1, n_points + 1, dtype=float)
    diagonal = (1.0 / dr**2 + int(l) * (int(l) + 1) / (2.0 * r * r) - z / r)
    off = np.full(n_points - 1, -0.5 / dr**2)
    hamiltonian = np.diag(diagonal)
    hamiltonian += np.diag(off, 1) + np.diag(off, -1)
    return hamiltonian, r, dr


@dataclass(frozen=True)
class HydrogenBoxResult:
    """All quantities needed to audit the finite-box calculation."""

    z: float
    rmax: float
    n_points: int
    dr: float
    radius: np.ndarray
    s_energies: np.ndarray
    s_vectors: np.ndarray
    p_energies: np.ndarray
    p_vectors: np.ndarray
    dipoles_z: np.ndarray
    ground_energy: float
    p2_energy: float
    dipole_z: float
    transition_energy: float
    line_strength: float
    trk_sum: float

    @property
    def ground_vector(self) -> np.ndarray:
        return self.s_vectors[:, 0]

    @property
    def p2_vector(self) -> np.ndarray:
        return self.p_vectors[:, 0]


def finite_box_solution(z: float = 1.0, rmax: float = 60.0,
                       n_points: int = 800) -> HydrogenBoxResult:
    """Solve the l=0 and l=1 radial problems and form the dipole response."""
    z = _positive_float(z, "z")
    rmax = _positive_float(rmax, "rmax")
    n_points = _positive_int(n_points, "n_points", 8)
    h0, radius, dr = radial_hamiltonian(0, z, rmax, n_points)
    h1, radius_p, dr_p = radial_hamiltonian(1, z, rmax, n_points)
    if not np.array_equal(radius, radius_p) or dr != dr_p:
        raise RuntimeError("inconsistent radial grids")
    s_energies, s_vectors = np.linalg.eigh(h0)
    p_energies, p_vectors = np.linalg.eigh(h1)
    # Eigenvectors are Euclidean-normalized.  Multiplying by dr**(-1/2)
    # produces radial functions normalized under ∫|u(r)|²dr=1.
    s_vectors = s_vectors / np.sqrt(dr)
    p_vectors = p_vectors / np.sqrt(dr)
    ground = s_vectors[:, 0]
    radial_dipoles = p_vectors.T @ (radius * ground) * dr
    dipoles_z = radial_dipoles / np.sqrt(3.0)
    ground_energy = float(s_energies[0])
    p2_energy = float(p_energies[0])
    transition = p2_energy - ground_energy
    line_strength = oscillator_strength_from_dipole(transition, float(dipoles_z[0]), "z")
    all_delta = p_energies - ground_energy
    trk = float(2.0 * np.sum(all_delta * dipoles_z * dipoles_z))
    return HydrogenBoxResult(
        z=z,
        rmax=rmax,
        n_points=n_points,
        dr=dr,
        radius=radius,
        s_energies=s_energies,
        s_vectors=s_vectors,
        p_energies=p_energies,
        p_vectors=p_vectors,
        dipoles_z=dipoles_z,
        ground_energy=ground_energy,
        p2_energy=p2_energy,
        dipole_z=float(dipoles_z[0]),
        transition_energy=float(transition),
        line_strength=float(line_strength),
        trk_sum=trk,
    )


def green_response(result: HydrogenBoxResult, photon_energy: float | Iterable[float] | np.ndarray,
                   eta: float = 2.0e-3, continuum_only: bool = False) -> np.ndarray | float:
    """Return ``-Im <d|(ω+E0-H+iη)^-1|d>`` in a pole expansion.

    The finite box supplies a true bound 2p pole and a ladder of positive-energy
    pseudostates.  ``continuum_only=True`` retains only positive-energy
    pseudostates.  The latter is a controlled finite-box approximation and is
    explicitly not a unit-flux Coulomb continuum calculation.
    """
    eta = _positive_float(eta, "eta")
    raw = photon_energy if np.isscalar(photon_energy) or isinstance(photon_energy, np.ndarray) else list(photon_energy)
    omega = np.asarray(raw, dtype=float)
    if omega.ndim > 1 or np.any(~np.isfinite(omega)):
        raise ValueError("photon_energy must be finite and scalar or one-dimensional")
    delta = result.p_energies - result.ground_energy
    weights = result.dipoles_z * result.dipoles_z
    if continuum_only:
        keep = result.p_energies > 0.0
        delta, weights = delta[keep], weights[keep]
    values = np.atleast_1d(omega)
    denominator = values[:, None] - delta[None, :] + 1j * eta
    response = -np.imag(np.sum(weights[None, :] / denominator, axis=1))
    if omega.ndim == 0:
        return float(response[0])
    return response


def trk_sum(result: HydrogenBoxResult, continuum_only: bool = False) -> float:
    """Return the finite-box z-polarized TRK sum.

    ``continuum_only`` excludes discrete bound p poles.  The complete finite
    box sum approaches one as the grid is refined.  A continuum-only partial
    sum is not expected to equal one because bound-state oscillator strength is
    deliberately omitted.
    """
    delta = result.p_energies - result.ground_energy
    weights = result.dipoles_z * result.dipoles_z
    if continuum_only:
        keep = result.p_energies > 0.0
        delta, weights = delta[keep], weights[keep]
    return float(2.0 * np.sum(delta * weights))


def convergence_table(configurations: Iterable[tuple[float, int]] = ((60.0, 199), (60.0, 399), (60.0, 799)),
                      z: float = 1.0) -> list[dict[str, float | int]]:
    """Run an explicit grid-refinement study with no material parameters."""
    exact = analytic_1s_2p(z)
    rows: list[dict[str, float | int]] = []
    for rmax, n_points in configurations:
        result = finite_box_solution(z=z, rmax=rmax, n_points=n_points)
        ground = result.ground_vector
        adjacent = float((ground[:-1] @ ground[1:]) * result.dr)
        alpha = static_polarizability(result)
        rows.append({
            "rmax": float(rmax),
            "n_points": int(n_points),
            "dr": float(result.dr),
            "transition_energy": result.transition_energy,
            "transition_energy_ev": result.transition_energy * HARTREE_TO_EV,
            "transition_energy_error": abs(result.transition_energy - exact["transition_energy"]),
            "transition_energy_error_ev": abs(result.transition_energy - exact["transition_energy"]) * HARTREE_TO_EV,
            "dipole_z_abs": abs(result.dipole_z),
            "ground_energy": result.ground_energy,
            "ground_energy_error": abs(result.ground_energy - exact["energy_1s"]),
            "p2_energy": result.p2_energy,
            "p2_energy_error": abs(result.p2_energy - exact["energy_2p"]),
            "line_strength": result.line_strength,
            "line_strength_error": abs(result.line_strength - exact["oscillator_strength_total"]),
            "trk_sum": result.trk_sum,
            "trk_error": abs(result.trk_sum - 1.0),
            "trk_discrete_residual": abs(result.trk_sum - (2 + adjacent) / 3),
            "positive_pseudostate_strength": trk_sum(result, continuum_only=True),
            "static_polarizability": alpha,
            "static_polarizability_error": abs(alpha - 4.5 / z**4),
        })
    return rows


def static_polarizability(result: HydrogenBoxResult) -> float:
    """Static electric dipole polarizability in atomic units."""
    gaps = result.p_energies - result.ground_energy
    return float(2.0 * np.sum(result.dipoles_z**2 / gaps))


def run_benchmark() -> dict:
    """Compute grid and box convergence, plus a separate direct-resolvent test."""
    grid = convergence_table()
    box = convergence_table(((8., 79), (12., 119), (16., 159), (24., 239), (40., 399)))
    exact = analytic_1s_2p()
    orders = {}
    for key in ("ground_energy_error", "p2_energy_error", "transition_energy_error",
                "line_strength_error", "trk_error", "static_polarizability_error"):
        orders[key] = [float(np.log2(a[key] / b[key])) for a, b in zip(grid, grid[1:])]

    # Use only numerical pairs to cancel the leading h² error. Keep the raw
    # grid results and the analytic comparison separate from this estimate.
    richardson = []
    for coarse, fine in zip(grid, grid[1:]):
        estimate = {name: (4*fine[name] - coarse[name])/3 for name in
                    ("transition_energy_ev", "line_strength", "trk_sum", "static_polarizability")}
        richardson.append({
            "steps": [coarse["dr"], fine["dr"]],
            **estimate,
            "transition_energy_error_ev": abs(estimate["transition_energy_ev"] - exact["transition_energy_ev"]),
            "line_strength_error": abs(estimate["line_strength"] - exact["oscillator_strength_total"]),
        })

    # Construct the resolvent directly, independent of the p-state pole expansion.
    check = finite_box_solution(rmax=16., n_points=79)
    hp, radius, dr = radial_hamiltonian(1, 1.0, 16., 79)
    source = radius * check.ground_vector / np.sqrt(3.)
    frequencies = np.array([0.30, 0.375, 0.45, 0.58, 1.7])
    eta = 0.03
    pole = green_response(check, frequencies, eta)
    direct = []
    for w in frequencies:
        matrix = (w + check.ground_energy + 1j * eta) * np.eye(79) - hp
        direct.append(float(-np.imag(np.vdot(source, np.linalg.solve(matrix, source))) * dr))

    metrics = {
        "richardson_transition_error_ev": richardson[-1]["transition_energy_error_ev"],
        "richardson_line_error": richardson[-1]["line_strength_error"],
        "transition_energy_abs_error_ev": grid[-1]["transition_energy_error_ev"],
        "oscillator_strength_abs_error": grid[-1]["line_strength_error"],
        "static_polarizability_abs_error": grid[-1]["static_polarizability_error"],
        "trk_abs_error": grid[-1]["trk_error"],
        "trk_discrete_max_abs": max(row["trk_discrete_residual"] for row in grid + box),
        "min_grid_order": min(min(sequence) for sequence in orders.values()),
        "small_box_strength_shift": abs(box[0]["line_strength"] - box[-1]["line_strength"]),
        "box_24_to_40_strength_shift": abs(box[-2]["line_strength"] - box[-1]["line_strength"]),
        "direct_vs_poles_max_abs": float(np.max(np.abs(pole - direct))),
        "min_retarded_response": float(np.min(pole)),
    }
    limits = {
        "richardson_transition_error_ev": ("le", 0.0003),
        "richardson_line_error": ("le", 5e-6),
        "transition_energy_abs_error_ev": ("le", 0.02),
        "oscillator_strength_abs_error": ("le", 0.001),
        "static_polarizability_abs_error": ("le", 0.021),
        "trk_abs_error": ("le", 0.001),
        "trk_discrete_max_abs": ("le", 1e-10),
        "min_grid_order": ("ge", 1.85),
        "small_box_strength_shift": ("ge", 0.1),
        "box_24_to_40_strength_shift": ("le", 1e-5),
        "direct_vs_poles_max_abs": ("le", 1e-10),
        "min_retarded_response": ("ge", 0.0),
    }
    checks = {key: bool(metrics[key] <= target if direction == "le" else metrics[key] >= target)
              for key, (direction, target) in limits.items()}
    return {
        "schema": "xas-hydrogen/1",
        "problem": "one electron, infinite nuclear mass, unsoftened Coulomb potential, 1s electric dipole",
        "eligible_for_material_ranking": False,
        "constants": {"hartree_ev": HARTREE_TO_EV, "source": "CODATA 2022"},
        "units": {"rmax": "a0", "dr": "a0", "energy": "Eh unless suffixed _ev",
                  "oscillator_strength": "dimensionless", "dipole_z_abs": "a0",
                  "static_polarizability": "atomic units", "response": "a0^2/Eh"},
        "reference": {**exact, "trk_sum": 1.0, "static_polarizability": 4.5},
        "fixed_radius": grid,
        "fixed_grid_spacing": box,
        "observed_grid_orders": orders,
        "richardson": richardson,
        "positive_energy_interpretation": "box pseudostates only, no continuum cross section",
        "response_check": {"rmax": 16.0, "n_points": 79, "eta": eta,
                           "frequencies": frequencies.tolist(), "poles": pole.tolist(), "direct": direct},
        "metrics": metrics,
        "limits": limits,
        "checks": checks,
        "passed": all(checks.values()),
    }
