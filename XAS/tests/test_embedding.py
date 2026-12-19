"""Verification for a two-channel open model, independent of experimental data."""
import unittest
from dataclasses import replace

import numpy as np

from src.embedding import (
    make_model, projected_green, response, surface_green, finite_reference,
    run_benchmark,
)


class TestEmbedding(unittest.TestCase):
    def setUp(self):
        self.model = make_model()

    def test_retarded_surface_against_continuum_quadrature(self):
        # Sine functions on the half-line have weight 2 sin²(k)/π at site one.
        m = self.model
        k = np.arange(1, 4096) * (np.pi / 4096)
        weight = (2 / 4096) * np.sin(k)**2
        for e in [-3.2, -1.2, 0, 0.91, 3.1]:
            z = e + 0.03j
            values = [weight @ (1 / (z - a - 2*t*np.cos(k)))
                      for a, t in zip(m.centers, m.hoppings)]
            ref = m.modes @ np.diag(values) @ m.modes.conj().T
            np.testing.assert_allclose(surface_green(z, m), ref, atol=2e-13, rtol=0)

    def test_band_edges_and_asymptotic_branch(self):
        m = self.model
        for i, (a, t) in enumerate(zip(m.centers, m.hoppings)):
            for sign in (-1, 1):
                g = surface_green(a + sign*2*abs(t), m)
                v = m.modes[:, i]
                np.testing.assert_allclose(v.conj() @ g @ v, sign/abs(t),
                                           atol=5e-8, rtol=0)
        for z in (-1e8+0.01j, 1e8+0.01j, 1e8j):
            np.testing.assert_allclose(z*surface_green(z, m), np.eye(2),
                                       atol=2e-8, rtol=0)

    def test_uniform_half_line_is_transparent(self):
        m = make_model(homogeneous=True)
        for z in (-0.3, -2.0, 0.14+1.e-8j, 3.0+0.01j):
            for cut in (0, 1, 2, 6):
                np.testing.assert_allclose(projected_green(z, m, cut),
                                           surface_green(z, m), atol=2e-12, rtol=0)

    def test_dense_reference_and_complex_source(self):
        m = self.model
        d = np.array([1., 0.7j])
        for z in (-1.8+0.32j, 0.28+0.32j, 1.6+0.32j):
            ref = finite_reference(z, m, cells=120)
            for cut in (0, 1, 2, 5):
                g = projected_green(z, m, cut)
                np.testing.assert_allclose(g, ref, rtol=0, atol=1e-11)
                self.assertAlmostEqual(response(g, d),
                                       -np.vdot(d, ref @ d).imag/np.pi, places=11)

    def test_independent_unitary_rotations_of_local_channels(self):
        m = self.model
        rng = np.random.default_rng(86)
        u = [np.linalg.qr(rng.normal(size=(2, 2)) +
                          1j*rng.normal(size=(2, 2)))[0] for _ in range(4)]
        other = replace(m,
            onsite=np.array([u[i].conj().T @ h @ u[i] for i, h in enumerate(m.onsite)]),
            links=np.array([u[i].conj().T @ v @ u[i+1] for i, v in enumerate(m.links)]),
            modes=u[-1].conj().T @ m.modes)
        z, d = 0.35 + 1e-5j, np.array([0.4j, 0.8])
        ref = response(projected_green(z, m, 0), d)
        for cut in (0, 1, 2, 3, 5):
            val = response(projected_green(z, other, cut), u[0].conj().T @ d)
            self.assertAlmostEqual(ref, val, places=12)

    def test_reject_nonretarded_and_invalid_boundary_inputs(self):
        for z in (-1j, complex('nan'), complex('infj')):
            with self.assertRaises(ValueError):
                surface_green(z, self.model)
        for cut in (-1, 0.5, True):
            with self.assertRaises(ValueError):
                projected_green(0.6+0.1j, self.model, cut)
        with self.assertRaises(ValueError):
            projected_green(0.6+0.1j, self.model, 2, interface='typo')

    def test_reproducible_checks_include_destructive_controls(self):
        report = run_benchmark()
        self.assertTrue(report['passed'], report)
        self.assertFalse(report['eligible_for_material_ranking'])
        self.assertGreater(report['metrics']['diagonal_interface_relative_l2'], 0.01)
        self.assertGreater(report['metrics']['hard_wall_relative_l2'], 0.1)
        self.assertLess(report['metrics']['boundary_max_abs'], 1e-9)
        self.assertLess(report['metrics']['reflection_max_amplitude'], 1e-11)
        self.assertLess(report['metrics']['flux_balance_max_abs'], 1e-9)


if __name__ == '__main__':
    unittest.main()
