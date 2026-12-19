"""Independent checks against dense poles, linear solves and charge scaling."""
import shutil
import unittest

import numpy as np

from src.hydrogen import finite_box_solution, green_response, radial_hamiltonian
from src.projected_radial import radial_kernel


@unittest.skipUnless(shutil.which("c++"), "C++17 compiler unavailable")
class TestProjectedRadial(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        builder = radial_kernel()
        cls.radial = builder.__enter__()
        cls.addClassCleanup(builder.__exit__, None, None, None)

    def test_all_frequencies_and_discrete_sum_rule(self):
        energies = np.linspace(0.3, 0.9, 241) + 0.003j
        for n in (99, 199, 399):
            box = finite_box_solution(n_points=n)
            reference = np.sum(box.dipoles_z**2 / (
                energies[:, None] - (box.p_energies - box.ground_energy)), axis=1)
            for backend in self.radial.backends:
                with self.subTest(n=n, backend=backend):
                    x = self.radial.solve(energies, n_points=n, backend=backend)
                    np.testing.assert_allclose(x.response, reference, rtol=1e-9, atol=1e-9)
                    np.testing.assert_allclose(-x.response.imag,
                        green_response(box, energies.real, eta=0.003), rtol=1e-9, atol=1e-9)
                    self.assertGreater(np.min(-x.response.imag), 0)
                    self.assertAlmostEqual(x.ground_energy, box.ground_energy, places=10)
                    self.assertAlmostEqual(x.p2_energy, box.p2_energy, places=10)
                    self.assertAlmostEqual(x.line_strength, box.line_strength, places=10)
                    self.assertAlmostEqual(x.trk_sum, box.trk_sum, places=10)
                    self.assertLess(x.trk_residual, 1e-10)
                    self.assertLess(x.norm_error, 1e-12)
                    self.assertLess(x.eigen_residual, 1e-10)

    def test_direct_linear_solve_permuted_grid(self):
        box = finite_box_solution(rmax=15., n_points=63)
        h, radius, dr = radial_hamiltonian(1, 1., 15., 63)
        b = box.ground_vector * radius * np.sqrt(dr / 3)
        energies = np.array([.512 + 0.02j, .355 + 0.0004j, -.4 + 1j, .512 + 0.02j])
        reference = [b @ np.linalg.solve((box.ground_energy+w)*np.eye(63)-h, b)
                     for w in energies]
        x = self.radial.solve(energies, n_points=63, rmax=15.)
        np.testing.assert_allclose(x.response, reference, rtol=1e-10, atol=1e-10)

    def test_pole_residue_and_coulomb_scaling(self):
        base = self.radial.solve([0.38 + 0.01j], n_points=799)
        gap = base.p2_energy - base.ground_energy
        self.assertLess(abs(gap - .375), .001)
        self.assertLess(abs(base.line_strength - 8192/19683), .001)
        eta = 1.e-6
        energies = np.array([gap+1j*eta, .75+.03j])
        x = self.radial.solve(energies, n_points=799)
        self.assertAlmostEqual(-eta * x.response[0].imag * 2 * gap, x.line_strength, places=9)
        y = self.radial.solve(energies*4, z=2., rmax=30., n_points=799)
        np.testing.assert_allclose(y.response * 16, x.response, rtol=2e-7)
        self.assertAlmostEqual(y.line_strength, x.line_strength, places=9)

    def test_invalid_input_never_returns_partial_result(self):
        for grid in ([], [[1j]], [1j, .1], [1j, -1j], [1j, np.nan+1j]):
            with self.assertRaises(ValueError):
                self.radial.solve(grid)
        for kw in (dict(n_points=7), dict(n_points=10.1), dict(rmax=np.inf),
                   dict(z=0.), dict(backend='unknown')):
            with self.assertRaises(ValueError):
                self.radial.solve([1j], **kw)

    def test_abi_rejects_bad_shapes_and_non_retarded_frequencies(self):
        energies = np.array([0.38, 0.01, 0.40, 0.02])
        g = np.empty_like(energies)
        stats = np.empty(7)
        for a, b, c in ((3, 4, 7), (4, 2, 7), (4, 4, 6), (0, 0, 7)):
            self.assertEqual(self.radial.fn(63, 15., 1., 0, energies, a, g, b, stats, c), 1)
        energies[-1] = -0.02
        self.assertEqual(self.radial.fn(63, 15., 1., 0, energies, 4, g, 4, stats, 7), 2)
