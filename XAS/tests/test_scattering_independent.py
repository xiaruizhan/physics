"""Independent elastic-scattering tests with no XAS observations.

Only the atomic ground state, lattice, constants and the operators under test
are reused. The dense oracle uses complex-m Clebsch-Gordan states, finite-
sphere projection of translated fields and far-field angular integration.
It does not reuse real-harmonic rotations, Gaunt tables, Pauli maps, symmetry
reductions, analytic translation matrices or the local flux identity.
"""
import unittest

import numpy as np
from scipy.integrate import solve_ivp
from scipy.interpolate import CubicSpline
from scipy.special import spherical_jn, spherical_yn, sph_harm_y

from src import foil_cluster as fc, rel_atom, scattering as sc, spinor
from src.atomic_photo import ALPHA, BOHR_M, HARTREE_EV


def _sphere(n):
    """Polar Gauss rule and a shifted azimuthal grid, normalized by 4 pi."""
    z, w = np.polynomial.legendre.leggauss(n)
    phi = 2*np.pi*(np.arange(2*n+1)+.37)/(2*n+1)
    z, phi = np.meshgrid(z, phi, indexing="ij")
    r = np.sqrt(1-z*z)
    return (np.column_stack(((r*np.cos(phi)).ravel(), (r*np.sin(phi)).ravel(), z.ravel())),
            np.repeat(w/(2*(2*n+1)), 2*n+1))


def _waves(r, L):
    norm = np.linalg.norm(r, axis=-1)
    theta = np.arccos(np.clip(r[..., 2]/norm, -1., 1.))
    phi = np.arctan2(r[..., 1], r[..., 0])
    return np.sqrt(4*np.pi)*np.concatenate([
        sph_harm_y(l, np.arange(-l, l+1), theta[..., None], phi[..., None])
        for l in range(L+1)], axis=-1)


def _plus(l):
    """Spin-up m and spin-down m+1 belong to the same total-m projection."""
    a = np.zeros((2*(2*l+1), 2*l+2))
    for m in range(-l, l+1):
        a[2*(m+l), m+l+1] = np.sqrt((l+m+1)/(2*l+1))
        a[2*(m+l)+1, m+l] = np.sqrt((l-m+1)/(2*l+1))
    return a@a.T


def _flux(r, L, k, t, d):
    """Solve the unreduced 2 N (L+1)^2 by six system in a complex basis."""
    m = (L+1)**2
    ell = np.repeat(np.arange(L+1), 2*np.arange(L+1)+1)
    n = 2*m*len(r)
    T = np.zeros((2*m, 2*m), complex)
    for l in range(L+1):
        cut = slice(2*l*l, 2*(l+1)**2)
        p = _plus(l)
        T[cut, cut] = p*t[-l-1] + (np.eye(len(p))-p)*t.get(l, 0.)
    drive = np.zeros((n, 6), complex)
    drive[2:8] = _plus(1)*d[-2] + (np.eye(6)-_plus(1))*d[1]
    system = np.eye(n, dtype=complex)
    # Resolve outgoing waves on a small sphere about the receiving site.
    # Projecting off-centre fields onto regular partial waves determines
    # each translation block including odd (s,p) and even (p,p) signs.
    a = min(.85/k, .18*np.min(np.linalg.norm(r[1:], axis=1)))
    u, w = _sphere(11)
    proj = (_waves(u, L).conj().T*w[None, :])/spherical_jn(ell[:, None], k*a)
    for i, ri in enumerate(r):
        js = np.flatnonzero(np.arange(len(r)) != i)
        point = ri-r[js, None, :] + a*u[None, :, :]
        kr = k*np.linalg.norm(point, axis=-1, keepdims=True)
        radial = spherical_jn(ell, kr) + 1j*spherical_yn(ell, kr)
        local = proj @ (_waves(point, L)*radial)
        for j, block in zip(js, local, strict=True):
            system[2*m*i:2*m*(i+1), 2*m*j:2*m*(j+1)] = -T@np.kron(block, np.eye(2))
    fields = np.linalg.solve(system, drive).reshape(len(r)*m, 12)
    u, w = _sphere(32)
    outgoing = _waves(u, L)*(-1j)**ell
    phase = np.exp(-1j*k*(u@r.T))
    far = (phase[:, :, None]*outgoing[:, None, :]).reshape(len(u), -1)@fields
    return float(w@np.sum(np.abs(far)**2, axis=1)/6)


def _ode(atom, kinetic_eV, radius, kap):
    """Integrate the angular channel in log(r), then match the two spinors."""
    c, z = atom.c, atom.Z
    e = kinetic_eV/HARTREE_EV
    k = np.sqrt(e*(2+e/c**2))
    l = kap if kap > 0 else -kap-1
    funcs = CubicSpline(atom.r, np.column_stack((atom.r*atom.v, atom.large_1s)))
    small = CubicSpline(atom.midpoints, atom.small_1s)

    def rhs(logr, state):
        r = np.exp(logr)
        rv, core_p = funcs(r)
        p, q, _ = state
        offset = (r*e-rv)/c
        return [-kap*p+(2*c*r+offset)*q, kap*q-offset*p, r*r*(p*core_p+q*small(r))]

    gamma = np.sqrt(kap**2-(z/c)**2)
    sol = solve_ivp(rhs, np.log([1.e-7, radius]), [1., (gamma+kap)*c/z, 0.],
                    method="DOP853", rtol=2.e-11, atol=1.e-14)
    if not sol.success:
        raise ArithmeticError("adaptive Dirac integration failed")
    p, q, dip = sol.y[:, -1]

    def free(fn):
        x = k*radius
        big = x*fn(l, x)
        small_component = k*((1+kap)*fn(l, x)+x*fn(l, x, True))/(2*c+e/c)
        return np.array([big, small_component])

    incoming = free(spherical_jn)
    outgoing = incoming + 1j*free(spherical_yn)
    # C psi_inside = psi_regular + t psi_outgoing at the discontinuous step.
    amplitude, t = np.linalg.solve(np.column_stack(([p, q], -outgoing)), incoming)
    # Place the continuum in a large box. The density of states per unit
    # energy is R/(pi*dE/dk), the norm squared is R*(1+|Q/P|_amp²)/2.
    group_velocity = k/(1+e/c**2)
    amplitude_ratio = k/(2*c+e/c)
    normalization = np.sqrt(2/(np.pi*group_velocity*(1+amplitude_ratio**2)))
    return t, amplitude*dip*normalization


class IndependentScattering(unittest.TestCase):
    def test_pauli_p_half_explicit_cartesian(self):
        # In the real (x,y,z) orbital basis the j=1/2 subspace is the
        # image of chi -> (sigma_x chi,sigma_y chi,sigma_z chi)/sqrt(3).
        sigma = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
        CG = sigma.reshape(6, 2)/np.sqrt(3.)
        np.testing.assert_allclose(np.eye(6)-sc.jplus(1), CG@CG.conj().T, atol=1.e-14)

    def test_dimer_exact_resummation(self):
        r = np.array([[0., 0., 0.], [0., 0., 3.2]])
        op = sc.Cluster(r, np.eye(3)[None], 1)
        x = np.array([1.23, 2.17, 4.91])
        h0 = -1j*np.exp(1j*x)/x
        h1 = -np.exp(1j*x)*(1+1j/x)/x
        h2 = 3*h1/x-h0
        t = np.expm1(2j*np.array([.32, -.47, .62]))/2
        zero = np.zeros_like(t)
        d = {1: np.ones_like(x), -2: np.ones_like(x)}
        # Only the z dipole couples to a neighbouring s centre. Each
        # outward and return leg contributes +sqrt(3)*h1. The geometrical
        # sum over s rescattering includes repeated visits to the origin.
        expected = 1. + (t*h1**2/(1-(t*h0)**2)).real
        actual = op.strength(x/3.2, {-1: t, 1: zero, -2: zero}, d)
        np.testing.assert_allclose(actual, expected, atol=2.e-13, rtol=0.)
        self.assertGreater(max(abs(expected-1.)), .1)
        # Two transverse p channels and one longitudinal channel. The
        # source-site optical correction contains the full (1+2t) factor.
        ht, hl = h0+h2, h0-2*h2
        def feedback(h):
            return (1+2*t)*t*h**2/(1-(t*h)**2)
        expected = 1. + (2*feedback(ht)+feedback(hl)).real/3
        actual = op.strength(x/3.2, {-1: zero, 1: t, -2: t}, d)
        np.testing.assert_allclose(actual, expected, atol=2.e-13, rtol=0.)
        self.assertGreater(max(abs(expected-1.)), .1)

    def test_physical_complex_m_flux_and_step_matching(self):
        with spinor.build_kernel() as lib:
            for z, w in ((41, 10.125), (40, 30.125)):
                with self.subTest(z=z):
                    a = rel_atom.solve(z, intervals=2400, tol=1.e-10)
                    r, group = sc.geometry(z, 2)
                    radius = np.min(np.linalg.norm(r[1:], axis=1))/2.
                    k, ts, ds = fc.match(lib, a, np.array([w]), radius, 3)
                    continuum = {}
                    for kap in (-1, 1, -2, 2, -4):
                        t0, d0 = _ode(a, w, radius, kap)
                        np.testing.assert_allclose(ts[kap][0], t0, rtol=1.e-6, atol=2.e-8)
                        if kap in ds:
                            continuum[kap] = d0
                            np.testing.assert_allclose(ds[kap][0], d0, rtol=1.e-6, atol=1.e-11)
                    # Check absolute Mb via oscillator strength. E1 times
                    # Y00 contributes 1/sqrt(3); the two occupied spins
                    # produce final j=1/2 and 3/2 traces 2 and 4.
                    photon = 18000.+w  # Arbitrary unit test, not a predicted edge.
                    line = (2*abs(continuum[1])**2+4*abs(continuum[-2])**2)/3
                    df = (2/3)*(photon/HARTREE_EV)*line
                    sigma = 2*np.pi**2*ALPHA*(BOHR_M**2/1.e-22)*df
                    np.testing.assert_allclose(fc.cross_section([photon], fc.single(ds)),
                                               [sigma], rtol=1.e-6, atol=0.)
                    full = _flux(r, 3, k[0], {j: v[0] for j, v in ts.items()},
                                 {j: v[0] for j, v in ds.items()})
                    reduced = sc.Cluster(r, group, 3).strength(k, ts, ds)[0]
                    np.testing.assert_allclose(reduced, full, rtol=5.e-8, atol=0.)
                    self.assertGreater(abs(reduced/fc.single(ds)[0]-1), .1)


if __name__ == "__main__":
    unittest.main()
