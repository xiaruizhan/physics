"""A verification problem for open boundaries, not a material XAS model.

Dimensionless energy.  H[n, n+1] = links[n] in the local region; its adjoint
is H[n+1, n].  The last local link connects to a semi-infinite periodic lead.
All matrices have two channels per site.  Only NumPy is required.
"""
from dataclasses import dataclass
import numpy as np


@dataclass(frozen=True)
class Chain:
    onsite: np.ndarray
    links: np.ndarray
    centers: np.ndarray
    hoppings: np.ndarray
    modes: np.ndarray

    def __post_init__(self):
        if (self.onsite.ndim != 3 or not len(self.onsite)
                or self.onsite.shape[1:] != (2, 2)
                or self.onsite.shape != self.links.shape
                or self.centers.shape != (2,) or self.hoppings.shape != (2,)
                or self.modes.shape != (2, 2)):
            raise ValueError("Expected a two-channel chain with one link per local cell.")
        if not all(np.isfinite(x).all() for x in (
                self.onsite, self.links, self.centers, self.hoppings, self.modes)):
            raise ValueError("Parameters must be finite.")
        if (not np.isrealobj(self.centers) or not np.isrealobj(self.hoppings)
                or not np.all(self.hoppings < 0)):
            raise ValueError("Use real lead bands with negative hoppings.")
        if not np.allclose(self.onsite, self.onsite.conj().transpose(0, 2, 1),
                           rtol=0, atol=1e-13):
            raise ValueError("Onsite terms must be Hermitian.")
        if not np.allclose(self.modes.conj().T @ self.modes, np.eye(2),
                           rtol=0, atol=1e-13):
            raise ValueError("The lead mode basis must be unitary.")

    def from_modes(self, values):
        return (self.modes * values) @ self.modes.conj().T

    def site(self, i):
        if i < len(self.onsite):
            return self.onsite[i]
        return self.from_modes(self.centers)

    def link(self, i):
        if i < len(self.links):
            return self.links[i]
        return self.from_modes(self.hoppings)


def make_model(homogeneous=False):
    """Three local cells with noncommuting crystal-field analogues and a lead."""
    u = np.array([[0.8, -0.6], [0.6, 0.8]])
    a = np.array([-0.375, 0.5])
    t = np.array([-1., -0.625])
    h = np.array([[[-0.64, 0.31], [0.31, 0.18]],
                  [[0.22, -0.37], [-0.37, -0.14]],
                  [[-0.15, 0.22], [0.22, 0.46]]])
    v = np.array([[[-0.92, 0.21], [-0.14, -0.69]],
                  [[-0.73, 0.16], [0.35, -0.77]],
                  [[-0.89, 0.24], [-0.16, -0.63]]])
    if homogeneous:
        h[:] = (u * a) @ u.T
        v[:] = (u * t) @ u.T
    return Chain(h, v, a, t, u)


def surface_green(z, model):
    """Retarded half-line surface resolvent, including the upper real-axis limit."""
    z = complex(z)
    if not np.isfinite(z) or z.imag < 0:
        raise ValueError("The retarded branch requires a finite energy with Im z >= 0.")
    # Canonical +0j selects the upper lip even when passed a signed negative zero.
    w = complex(z.real, z.imag or 0.) - model.centers
    radius = 2 * abs(model.hoppings)
    # Two principal roots give s ~ w on BOTH sides of the cuts.
    s = np.sqrt(w - radius) * np.sqrt(w + radius)
    return model.from_modes(2 / (w + s))


def _sigma(z, model, boundary):
    """Eliminate the exact exterior, including any local cells above the cut."""
    g = surface_green(z, model)
    for n in range(len(model.onsite) - 1, boundary, -1):
        v = model.links[n]
        g = np.linalg.solve(z*np.eye(2) - model.onsite[n] - v @ g @ v.conj().T,
                            np.eye(2))
    v = model.link(boundary)
    return v @ g @ v.conj().T


def _open_solution(z, model, boundary, interface):
    if (isinstance(boundary, (bool, np.bool_)) or
            not isinstance(boundary, (int, np.integer)) or boundary < 0):
        raise ValueError("Boundary must be a nonnegative cell index.")
    sigma = _sigma(z, model, boundary)
    if interface == 'diagonal':
        sigma = np.diag(np.diag(sigma))
    elif interface == 'wall':
        sigma = np.zeros_like(sigma)
    elif interface != 'exact':
        raise ValueError("Unknown interface.")
    size = 2 * (boundary + 1)
    a = z * np.eye(size, dtype=complex)
    for n in range(boundary + 1):
        i = 2*n
        a[i:i+2, i:i+2] -= model.site(n)
        if n < boundary:
            v = model.link(n)
            a[i:i+2, i+2:i+4] = -v
            a[i+2:i+4, i:i+2] = -v.conj().T
    a[-2:, -2:] -= sigma
    return np.linalg.solve(a, np.eye(size, 2)), sigma


def projected_green(z, model, boundary=2, interface='exact'):
    """P†(z-H)^{-1}P with P injecting both local channels at cell zero."""
    y, _ = _open_solution(z, model, boundary, interface)
    return y[:2]


def response(g, source):
    """Projected spectral measure. No positivity clipping or normalization."""
    return float(-np.vdot(source, g @ source).imag / np.pi)


def finite_reference(z, model, cells=120):
    """Independent finite-chain dense solve. 'cells' counts pristine lead cells."""
    if cells < 1 or not np.isfinite(z) or np.imag(z) <= 0:
        raise ValueError("Finite-chain check needs a nonempty lead and Im z > 0.")
    n = len(model.onsite)
    # Assemble directly using Kronecker products, with no surface or self-energy.
    h = np.zeros((2*(n+cells), 2*(n+cells)), dtype=complex)
    h[2*n:, 2*n:] = (np.kron(np.eye(cells), model.from_modes(model.centers)) +
                      np.kron(np.diag(np.ones(cells-1), 1) +
                              np.diag(np.ones(cells-1), -1),
                              model.from_modes(model.hoppings)))
    for j, (d, v) in enumerate(zip(model.onsite, model.links)):
        p, q = slice(2*j, 2*j+2), slice(2*j+2, 2*j+4)
        h[p, p], h[p, q], h[q, p] = d, v, v.conj().T
    return np.linalg.solve(z*np.eye(len(h)) - h, np.eye(len(h), 2))[:2]


def outgoing_reference(z, model):
    """Alternative solve retaining outgoing / decaying Bloch wave amplitudes.

    Uses k = arccos((z-a)/2t) and direct value matching instead of a surface
    Green function. Here all t < 0 and Im z > 0 so the principal Im k is positive.
    """
    if not np.isfinite(z) or np.imag(z) <= 0:
        raise ValueError("Use positive imaginary energy in the outgoing check.")
    n = len(model.onsite)
    k = np.arccos((z - model.centers) / (2*model.hoppings))
    a = np.zeros((n+1, 2, n+1, 2), dtype=complex)
    for j, (d, v) in enumerate(zip(model.onsite, model.links)):
        a[j, :, j, :] = z*np.eye(2) - d
        a[j, :, j+1, :] = -v if j+1 < n else -v @ model.modes
        a[j+1, :, j, :] = -v.conj().T
    # The last two unknowns are wave amplitudes, not lead-site channel values.
    a[n, :, n, :] = model.modes * (model.hoppings * np.exp(-1j*k))
    size = 2*(n+1)
    return np.linalg.solve(a.reshape(size, size), np.eye(size, 2))[:2]


def _loss(a):
    return (a.conj().T - a)/(2j)


def _reflection(e, m, wall):
    """Flux-normalized reflected amplitudes for an incident pristine lead."""
    x = (e - m.centers)/(2*m.hoppings)
    if np.any(abs(x) >= 1):
        raise ValueError("Both channels must propagate at this energy.")
    k = np.arccos(x)
    s = np.zeros((2, 2)) if wall else _sigma(e, m, len(m.onsite))
    s = m.modes.conj().T @ s @ m.modes
    incoming = np.diag(m.hoppings*np.exp(1j*k))
    r = np.linalg.solve(incoming.conj() - s, s - incoming)
    root_v = np.sqrt(-2*m.hoppings*np.sin(k))
    return root_v[:, None] * r / root_v[None, :]


# Thresholds refer only to this deterministic verification problem. Negative
# controls are lower bounds on detectable damage, not fitting objectives.
LIMITS = {
    'boundary_max_abs': ('le', 1e-9),
    'outgoing_max_abs': ('le', 1e-9),
    'dense_reference_max_abs': ('le', 1e-11),
    'min_loss_eigenvalue': ('ge', -1e-11),
    'min_interface_loss_eigenvalue': ('ge', -1e-11),
    'flux_balance_max_abs': ('le', 1e-9),
    'reflection_max_amplitude': ('le', 1e-11),
    'wall_reflection_min_singular_value': ('ge', 1-1e-11),
    'diagonal_interface_relative_l2': ('ge', 0.01),
    'hard_wall_relative_l2': ('ge', 0.1),
}


def run_benchmark():
    """Verify projection, interface invariance and conservation on fixed grids."""
    m = make_model()
    energies = np.linspace(-3., 3., 241)
    cuts = [0, 1, 2, 3, 6, 10]
    etas = [0.003, 0.07]
    d = np.array([1., 0.7j])/np.sqrt(1.49)
    boundary = outgoing = flux = 0.
    causal = passive = np.inf
    spectra = []
    for eta in etas:
        for e in energies:
            z = e + 1j*eta
            ref = outgoing_reference(z, m)
            g0 = projected_green(z, m, 0)
            for cut in cuts:
                y, sigma = _open_solution(z, m, cut, 'exact')
                g = y[:2]
                boundary = max(boundary, np.max(abs(g - g0)))
                outgoing = max(outgoing, np.max(abs(g - ref)))
                loss, escape = _loss(g), _loss(sigma)
                causal = min(causal, np.linalg.eigvalsh(loss)[0])
                passive = min(passive, np.linalg.eigvalsh(escape)[0])
                balance = eta*y.conj().T @ y + y[-2:].conj().T @ escape @ y[-2:]
                flux = max(flux, np.max(abs(loss - balance)))
            if eta == etas[-1]:
                spectra.append([response(projected_green(z, m, 2, kind), d)
                                for kind in ('exact', 'diagonal', 'wall')])
    exact, diag, wall = np.asarray(spectra).T
    dense_energies = [-2.4, -1.8, -0.62, 0., 0.28, 1.1, 1.6, 2.1]
    dense_eta, lead_length = 0.32, 120
    dense = max(np.max(abs(finite_reference(e+1j*dense_eta, m, lead_length)
                           - projected_green(e+1j*dense_eta, m, 2)))
                for e in dense_energies)
    waves = np.linspace(-0.70, 1.575, 92)
    reflect = max(np.linalg.norm(_reflection(e, m, False), 2) for e in waves)
    blocked = min(np.linalg.svd(_reflection(e, m, True), compute_uv=False)[-1]
                  for e in waves)
    metrics = {
        'boundary_max_abs': float(boundary),
        'outgoing_max_abs': float(outgoing),
        'dense_reference_max_abs': float(dense),
        'min_loss_eigenvalue': float(causal),
        'min_interface_loss_eigenvalue': float(passive),
        'flux_balance_max_abs': float(flux),
        'reflection_max_amplitude': float(reflect),
        'wall_reflection_min_singular_value': float(blocked),
        'diagonal_interface_relative_l2': float(np.linalg.norm(diag-exact)/np.linalg.norm(exact)),
        'hard_wall_relative_l2': float(np.linalg.norm(wall-exact)/np.linalg.norm(exact)),
    }
    checks = {k: bool(metrics[k] <= v if op == 'le' else metrics[k] >= v)
              for k, (op, v) in LIMITS.items()}
    return {
        'schema': 'xas-embedding/1',
        'problem': 'two-channel semi-infinite block Jacobi chain',
        'units': 'dimensionless',
        'eligible_for_material_ranking': False,
        'model': {k: getattr(m, k).tolist() for k in vars(m)},
        'grid': {'energy_min': -3., 'energy_max': 3., 'count': len(energies),
                 'etas': etas, 'boundaries': cuts, 'open_solves_checked': len(energies)*len(cuts)*len(etas),
                 'reflection_min_energy': float(waves[0]), 'reflection_max_energy': float(waves[-1]),
                 'reflection_count': len(waves), 'dense_energies': dense_energies,
                 'dense_eta': dense_eta, 'dense_lead_length': lead_length},
        'controls': {'boundary': 2, 'eta': etas[-1],
                     'source_real': d.real.tolist(), 'source_imag': d.imag.tolist()},
        'metrics': metrics, 'limits': LIMITS, 'checks': checks, 'passed': all(checks.values()),
    }
