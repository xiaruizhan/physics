"""Geometry-only finite cluster for testing 3-D tensor embedding.

Scalar/vector multipoles use derivatives of a dimensionless Coulomb kernel.
No elemental potentials, fitted spectra, incident energies or cross sections.
"""
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path

import numpy as np


@dataclass(frozen=True)
class Geometry:
    xyz: np.ndarray
    labels: tuple[str, ...]
    shell: np.ndarray
    absorber: int
    source_count: int
    source_hash: str


def read_cluster(path, shells=3):
    """Audit the repository's seven-column ATOMS records, retain complete shells."""
    if type(shells) is not int or shells < 1:
        raise ValueError('expected a positive number of shells')
    blob = Path(path).read_bytes()
    lines = [s.split() for s in blob.decode('utf-8').splitlines()
             if s.strip() and not s.lstrip().startswith('*')]
    start = lines.index(['ATOMS'])
    entries = lines[start+1:lines.index(['END'], start+1)]
    types = {}
    for item in lines[lines.index(['POTENTIALS'])+1:start]:
        if len(item) < 3 or int(item[0]) in types:
            raise ValueError('inconsistent POTENTIALS')
        types[int(item[0])] = item[2]
    if not entries or any(len(s) != 7 or types.get(int(s[3])) != s[4] for s in entries):
        raise ValueError('inconsistent ATOMS rows or atom types')
    centers = [i for i, s in enumerate(entries) if int(s[3]) == 0]
    if len(centers) != 1:
        raise ValueError('expected one ipot=0 site')
    xyz = np.array([s[:3] for s in entries], dtype=float)
    xyz -= xyz[centers[0]].copy()
    radii = np.linalg.norm(xyz, axis=1)
    if (not np.all(np.isfinite(xyz)) or len(set(map(tuple, xyz))) != len(entries)
            or len({int(s[6]) for s in entries}) != len(entries)
            or not np.allclose(radii, [float(s[5]) for s in entries], atol=1.e-4, rtol=0.)):
        raise ValueError('invalid or duplicate ATOMS coordinates, distance or index')
    order = np.argsort(radii, kind='stable')
    shell = np.r_[0, np.cumsum(np.diff(radii[order]) > 1.e-4)]
    if shell[-1] < shells or np.sum(shell == 0) != 1:
        raise ValueError('missing radial shells or ambiguous origin')
    selected = order[shell <= shells]
    return Geometry(xyz[selected], tuple(entries[j][4] for j in selected),
                    shell[:len(selected)], 0, len(entries), sha256(blob).hexdigest())


def build_operator(xyz):
    """Construct a real symmetric four-channel operator from coordinates in angstroms."""
    if np.iscomplexobj(xyz):
        raise ValueError('coordinates must be real')
    x = np.asarray(xyz, dtype=float)
    if x.ndim != 2 or x.shape[1] != 3 or not len(x) or not np.isfinite(x).all():
        raise ValueError('expected finite Cartesian coordinates')
    size = len(x)
    # d_ij = x_j - x_i. Derivatives are with respect to the two site coordinates.
    d = x[None, :, :] - x[:, None, :]
    r = np.linalg.norm(d, axis=-1)
    if not np.isfinite(r).all() or np.sum(r < 1.e-12) != size:
        raise ValueError('coincident sites or invalid separations')
    np.fill_diagonal(r, np.inf)
    inv = 1./r
    u = d*inv[..., None]
    field = (3*u[..., :, None]*u[..., None, :] - np.eye(3))*inv[..., None, None]**3
    h = np.zeros((size, size, 4, 4))
    h[:, :, 0, 0] = inv
    h[:, :, 1:, 0] = u * inv[..., None]**2
    h[:, :, 0, 1:] = -h[:, :, 1:, 0]
    h[:, :, 1:, 1:] = -field
    idx = np.arange(size)
    h[idx, idx, 1:, 1:] = field.sum(axis=1)
    return h.transpose(0, 2, 1, 3).reshape(4*size, 4*size)


def _problem(operator, absorber, energies):
    h = np.asarray(operator)
    z = np.asarray(energies, dtype=complex)
    if (h.ndim != 2 or h.shape[0] != h.shape[1] or len(h) % 4
            or not np.isrealobj(h) or not np.isfinite(h).all()
            or not np.allclose(h, h.T, rtol=0., atol=1.e-12)):
        raise ValueError('expected a real symmetric 4N by 4N operator')
    if (not isinstance(absorber, (int, np.integer)) or isinstance(absorber, bool)
            or not 0 <= absorber < len(h)//4):
        raise ValueError('invalid absorbing site')
    if z.ndim != 1 or not len(z) or not np.isfinite(z).all() or np.any(z.imag <= 0):
        raise ValueError('finite retarded energies required')
    return h, z


def _dipoles(dimension, index):
    d = np.zeros((dimension, 3))
    d[4*index+1:4*index+4] = np.eye(3)
    return d


def dense_tensor(operator, absorber, energies):
    """Solve on the entire cluster for three local Cartesian dipoles."""
    h, z = _problem(operator, absorber, energies)
    eye = np.eye(len(h))
    d = _dipoles(len(h), absorber)
    return np.stack([d.T @ np.linalg.solve(w*eye-h, d) for w in z])


def embedded_tensor(operator, absorber, inner, energies, *, diagonal_only=False, omit_outer=False):
    """Eliminate exterior sites without rebuilding onsite terms.

    The two flags deliberately break the embedding for negative controls.
    """
    h, z = _problem(operator, absorber, energies)
    sites = np.asarray(inner)
    if (sites.ndim != 1 or sites.dtype.kind not in 'iu' or absorber not in sites
            or len(np.unique(sites)) != len(sites) or np.any(sites < 0)
            or np.any(sites >= len(h)//4)):
        raise ValueError('inner sites must be distinct and include the absorber')
    src = int(np.flatnonzero(sites == absorber)[0])
    inside = (4*sites.astype(int)[:, None] + np.arange(4)).ravel()
    outside = np.setdiff1d(np.arange(len(h)), inside)
    local = h[np.ix_(inside, inside)]
    eye = np.eye(len(local))
    d = _dipoles(len(local), src)
    coupled = len(outside) > 0 and not omit_outer
    if coupled:
        # Real exterior modes reused for every complex energy.
        levels, modes = np.linalg.eigh(h[np.ix_(outside, outside)])
        links = h[np.ix_(inside, outside)] @ modes
    result = []
    for w in z:
        a = w*eye-local
        if coupled:
            sigma = (links/(w-levels)) @ links.T
            a -= np.diag(np.diag(sigma)) if diagonal_only else sigma
        result.append(d.T @ np.linalg.solve(a, d))
    return np.stack(result)


def loss_tensor(response):
    """Hermitian dissipative part (G† - G)/(2i), including complex polarizations."""
    g = np.asarray(response)
    if g.shape[-2:] != (3, 3) or not np.isfinite(g).all():
        raise ValueError('expected a finite 3 by 3 response tensor')
    return (g.conj().swapaxes(-1, -2) - g)/(2j)


def projected_loss(response, polarization):
    e = np.asarray(polarization, dtype=complex)
    if e.shape != (3,) or not np.isfinite(e).all() or not np.isclose(np.vdot(e,e), 1., atol=1.e-12, rtol=0.):
        raise ValueError('expected one unit polarization')
    return (e.conj() @ loss_tensor(response) @ e).real
