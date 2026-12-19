"""Independent checks of the relativistic atomic radial states."""
import unittest
import numpy as np
from src.rel_atom import NIST_C, rlda_xc, solve, point_orbital


class TestRelAtom(unittest.TestCase):
    def test_xc_derivative_including_macdonald_vosko(self):
        rho = np.geomspace(1.e-6, 1.e8, 50)
        h = rho*2.e-5
        def f(x):
            return x*rlda_xc(x)[0]
        np.testing.assert_allclose((f(rho+h)-f(rho-h))/(2*h), rlda_xc(rho)[1],
                                   atol=1.e-9, rtol=3.e-8)
        np.testing.assert_allclose(rlda_xc(np.zeros(3)), np.zeros((2, 3)))

    def test_point_coulomb_1s_and_2p_splitting(self):
        z = 41
        for n, kappa in ((1, -1), (2, 1), (2, -2)):
            gamma = np.sqrt(kappa*kappa-(z/NIST_C)**2)
            expected = NIST_C**2*(1/np.sqrt(1+(z/NIST_C/(n-abs(kappa)+gamma))**2)-1)
            coarse = point_orbital(z, n, kappa, intervals=1600)
            fine = point_orbital(z, n, kappa, intervals=3200)
            self.assertLess(abs((4*fine-coarse)/3-expected), 1.e-4)

    def test_neutral_charge_orthogonality_and_partial_hole(self):
        for hole in (0., .5):
            a = solve(41, intervals=1600, core_hole=hole)
            self.assertTrue(a.converged)
            self.assertLess(a.residual, 1.e-6)
            self.assertAlmostEqual(float(a.charges.sum()), 41.-hole, places=8)
            self.assertLess(a.orthogonality_error, 1.e-7)
            self.assertLess(a.eigenvalues['2p1/2'], a.eigenvalues['2p3/2'])
            self.assertLess(a.eps_1s, -680.)

    def test_no_false_convergence(self):
        a = solve(26, maxiter=1, intervals=800)
        self.assertFalse(a.converged)
        self.assertGreater(a.residual, 1.e-6)
        for kwargs in (dict(core_hole=.2), dict(intervals=30), dict(c=2.), dict(maxiter=0)):
            with self.assertRaises(ValueError):
                solve(26, **kwargs)

    def test_all_occupied_spinors_and_fine_structure(self):
        a = solve(41, intervals=1600)
        self.assertEqual(set(a.large), set(a.eigenvalues))
        self.assertEqual(set(a.small), set(a.kappa))
        self.assertEqual(a.kappa['2p1/2'], 1)
        self.assertEqual(a.kappa['2p3/2'], -2)
        for name in a.eigenvalues:
            self.assertEqual(a.large[name].shape, a.r.shape)
            self.assertEqual(a.small[name].shape, a.midpoints.shape)
            norm = a.large[name]**2@a.weights + a.small[name]**2@a.mid_weights
            self.assertLess(abs(norm-1.), 1.e-12)
        self.assertLess(a.large_1s[np.argmax(a.large_1s)]*
                        a.small_1s[np.argmax(a.large_1s)], 0.)

    def test_nist_reference_and_constrained_hole_regression(self):
        from experiments.rel_atom_check import atom_case
        nb = atom_case('Nb')
        external = nb['nist_error_Eh']
        self.assertLess(abs(external['eps_1s']), 1.e-3)
        self.assertLess(abs(external['total']), 1.e-2)
        self.assertLess(abs(external['eps_2p1/2']), 1.e-3)
        self.assertLess(abs(external['eps_2p3/2']), 1.e-3)
        energies = nb['extrapolated']
        self.assertGreater(energies['delta_scf_eV'], energies['initial_eV'])
        self.assertLess(abs(energies['simpson_eV']-energies['delta_scf_eV']), .1)

    def test_nonrelativistic_limit_requires_grid_extrapolation(self):
        small, large = [solve(41, intervals=n, c=1.e5) for n in (1200, 2400)]
        # Finite-grid splitting has a second-order discretization defect even at large c.
        def split(a):
            return a.eigenvalues['2p3/2']-a.eigenvalues['2p1/2']
        self.assertTrue(large.converged and small.converged)
        self.assertLess(abs((4*split(large)-split(small))/3), 2.e-5)
        self.assertLess(abs((4*large.eps_1s-small.eps_1s)/3+673.762530), 1.e-4)

    def test_independent_nodeless_phase_equation_on_same_field(self):
        # Large-component boundary-value phase vs the staggered spinor equations.
        from src.dirac import core_energy
        errors = []
        for n in (1200, 2400):
            a = solve(41, intervals=n, tol=1.e-10)
            phase_energy = core_energy(a, c=a.c)
            errors.append(phase_energy - a.eps_1s)
        self.assertLess(abs(errors[1]), abs(errors[0])/3.)
        self.assertLess(abs((4*errors[1]-errors[0])/3), 1.e-5)
