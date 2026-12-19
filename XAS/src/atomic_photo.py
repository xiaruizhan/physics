"""Independent-electron 1s -> continuum p dipole in a real local central potential."""
from dataclasses import dataclass
import numpy as np
from scipy.interpolate import CubicSpline
from scipy.special import spherical_jn, spherical_yn


HARTREE_EV = 27.211386245981
ALPHA = 7.2973525643e-3
BOHR_M = 5.29177210544e-11
AVOGADRO = 6.02214076e23


@dataclass(frozen=True)
class PhotoResult:
    threshold_eV: float
    kinetic_eV: np.ndarray
    open_channel: np.ndarray
    sigma_Mb: np.ndarray
    fit_residual: np.ndarray
    step: float
    tail_error: float


def mass_attenuation(sigma_Mb, molar_mass_g_mol):
    """Convert a partial cross section per atom in Mb to its contribution in cm²/g."""
    sigma = np.asarray(sigma_Mb, float)
    if (not np.isfinite(molar_mass_g_mol) or molar_mass_g_mol <= 0
            or not np.isfinite(sigma).all() or (sigma < 0).any()):
        raise ValueError('finite nonnegative cross section and positive molar mass required')
    return sigma * (AVOGADRO * 1.e-18 / molar_mass_g_mol)


def _basis(r, k, charge):
    """Unit-amplitude pair. Coulomb branch has an arbitrary *common* phase origin."""
    x = np.outer(r, k)
    if charge == 0:
        return x*spherical_jn(1, x), -x*spherical_yn(1, x)
    # Outgoing Coulomb series, order one. The constant phase cancels in |amplitude|.
    eta = -charge / k
    term = np.ones_like(x, complex)
    wave = term.copy()
    for n in range(1, 25):
        term *= (n*(n-1) - 2 - eta**2 + 1j*(2*n-1)*eta)/(2j*n*x)
        wave += term
    if not np.isfinite(wave).all() or np.max(np.abs(term)) > 1.e-9:
        raise ValueError('Coulomb asymptotic series needs a larger matching radius')
    wave *= np.exp(1j*(x-eta*np.log(2*x)))
    return wave.real, wave.imag


def _fit(waves, r, k, charge):
    """Return the energy-normalization multiplier and relative tail mismatch."""
    f, g = _basis(r, k, charge)
    nf = np.linalg.norm(f, axis=0)
    ng = np.linalg.norm(g, axis=0)
    f, g = f/nf, g/ng
    fg = np.sum(f*g, axis=0)
    det = 1-fg*fg
    if not (det > 1.e-7).all():
        raise ValueError('ill-conditioned tail projection')
    fx, gx = np.sum(f*waves, axis=0), np.sum(g*waves, axis=0)
    a, b = (fx-fg*gx)/det, (gx-fg*fx)/det
    amplitude = np.hypot(a/nf, b/ng)
    residual = np.linalg.norm(waves-f*a-g*b, axis=0)/np.linalg.norm(waves, axis=0)
    if (not np.isfinite(residual).all() or (residual > 1.e-4).any()
            or not np.isfinite(amplitude).all() or (amplitude <= 0).any()):
        raise ValueError('asymptotic fit failed, check potential, mesh and box length')
    return np.sqrt(2/(np.pi*k))/amplitude, residual


def _seed(r, rv_series, k2):
    # Frobenius solution u=r² sum a_n r^n, a_0=1 (normalization fixed at infinity).
    a = [np.ones_like(k2)]
    for n in range(1, 9):
        v = sum(2*coef*a[n-1-j] for j,coef in enumerate(rv_series[:n]))
        if n >= 2:
            v -= k2*a[n-2]
        a.append(v/(n*(n+3)))
    return r*r*sum(c*r**n for n,c in enumerate(a))


def _project(k, rv_series, g, source, h, indices, charge):
    """Numerov sweep on the uniform radial grid, batched over photoelectrons."""
    k2 = k*k
    w = np.empty((len(indices), len(k)))
    h2 = h*h
    x1, x2 = _seed(h,rv_series,k2), _seed(2*h,rv_series,k2)
    prev = (1-h2/12*(g[1]-k2))*x1
    q = (1-h2/12*(g[2]-k2))*x2
    moment = x1*source[1]+x2*source[2]
    pos = 0
    for j in range(3, len(g)):
        prev, q = q, 2*q-prev+h2*(g[j-1]-k2)*x2
        x2 = q/(1-h2/12*(g[j]-k2))
        moment += x2*source[j]
        if j == indices[pos]:
            w[pos] = x2
            pos += 1
    factor, residual = _fit(w, h*indices, k, charge)
    return moment*factor*h/3, residual


def photoionization(r, v, u1s, eps_1s, photon_eV, *, occupation=2, tail_charge=0., step=None):
    """Compute the partial K-shell cross section in Mb/atom.

    r is in bohr, strictly positive. v and eps_1s are in Hartree. v excludes
    centrifugal energy. u1s=r R_1s has unit radial norm per orbital. V ->
    -tail_charge/r. Only E_photon > -eps_1s is a continuum channel. At and
    below threshold the continuum contribution is set to zero, not evaluated.
    """
    r, v, u, omega = [np.asarray(x, float) for x in (r, v, u1s, photon_eV)]
    if (r.ndim != 1 or len(r) < 16 or r.shape != v.shape or r.shape != u.shape
            or not np.isfinite([r,v,u]).all() or r[0] <= 0 or (np.diff(r) <= 0).any()
            or omega.ndim != 1 or not omega.size or not np.isfinite(omega).all()
            or (omega <= 0).any() or not np.isfinite(eps_1s) or eps_1s >= 0
            or occupation not in (1,2) or not np.isfinite(tail_charge) or tail_charge < 0):
        raise ValueError('invalid central field, ground state, occupation or photon energies')
    if abs(np.trapezoid(np.r_[0.,u*u], np.r_[0.,r])-1) > .001:
        raise ValueError('1s reduced radial function is not normalized')
    tail = r >= .90*r[-1]
    tail_error = float(np.max(np.abs((r*v)[tail]+tail_charge)))
    if tail.sum() < 5 or tail_error > 1.e-4 or np.max(np.abs(u[tail])) > 1.e-6:
        raise ValueError('radial mesh does not reach the specified asymptotic region')

    threshold = float(-eps_1s * HARTREE_EV)
    energy = omega-threshold
    opened = energy > 0
    k = np.sqrt(2*energy[opened]/HARTREE_EV)
    sigma, fit = np.zeros_like(omega), np.zeros_like(omega)
    # Interpolate rV, which is regular even at a point nucleus.
    rv = CubicSpline(r, r*v)
    coeff = [float(rv(0., j))/a for j,a in enumerate((1,1,2,6))]
    z = max(1., abs(coeff[0]))
    h = min(.012, .05/z, .024/max(1., k.max(initial=0))) if step is None else step
    if (not np.isfinite(h) or h <= 0 or h*max(z,k.max(initial=0)) > .15
            or r[0]*z > .05 or r[-1]/h > 2_000_000):
        raise ValueError('unresolved origin or wavelength, or invalid uniform mesh')
    n = max(2048, 2*int(np.ceil(r[-1]/(2*h))))
    h = float(r[-1]/n)
    if k.size:
        mesh = h*np.arange(n+1)
        g = np.empty_like(mesh)
        g[1:] = 2/mesh[1:]**2+2*rv(mesh[1:])/mesh[1:]
        source = mesh*CubicSpline(np.r_[0.,r],np.r_[0.,u])(mesh)
        source[1:-1:2] *= 4
        source[2:-1:2] *= 2
        indices = np.linspace(int(np.ceil(.90*n)), n, 160, dtype=int)
        moment, fit[opened] = _project(k, coeff, g, source, h, indices, tail_charge)
        sigma[opened] = (occupation*(4*np.pi**2/3)*ALPHA*BOHR_M**2/1.e-22
                         * (omega[opened]/HARTREE_EV)*moment**2)
        if not np.isfinite(sigma).all():
            raise ValueError('nonfinite continuum response')
    return PhotoResult(threshold, energy, opened, sigma, fit, h, tail_error)
