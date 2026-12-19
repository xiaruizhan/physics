"""Atomic units throughout. Use independent Coulomb, functional and SCF checks."""
import unittest

import numpy as np

from src.atom import solve, hartree, local_xc


class TestAtom(unittest.TestCase):
    def test_coulomb_analytic_state_and_variational_trial(self):
        for z in (1, 26, 41):
            with self.subTest(z=z):
                a = solve(z, model='bare')
                self.assertTrue(a.converged)
                self.assertEqual(a.iterations, 1)
                np.testing.assert_allclose(a.v, -z/a.r)
                exact = 2*z**1.5 * a.r * np.exp(-z*a.r)
                self.assertLess(abs(a.eps_1s/(-.5*z*z)-1.), 1.e-5)
                self.assertLess(np.dot(a.weights, (a.u1s-exact)**2), 1.e-9)
                self.assertAlmostEqual(np.dot(a.weights, a.u1s**2), 1., places=12)
                trial = 2*a.r*np.exp(-.8*z*a.r)
                kinetic = .5*np.sum(np.diff(np.r_[0., trial, 0.])**2/np.diff(np.r_[0., a.r, 40.]))
                energy = (kinetic+np.dot(a.weights, a.v*trial**2))/np.dot(a.weights, trial**2)
                self.assertGreater(energy, a.total_energy)

    def test_hartree_shells_and_energy_derivative(self):
        r = np.array([.1, .2, .6, 1., 3.])
        q = np.array([.03, .06, .21, .2, .5])
        direct = 1./np.maximum.outer(r, r)
        np.testing.assert_allclose(hartree(r,q), direct @ q, atol=1.e-14)
        u = np.array([.15, -.03, .12, -.02, -.22])
        h = 1.e-5
        def energy(p):
            return .5*p @ hartree(r,p)
        self.assertAlmostEqual((energy(q+h*u)-energy(q-h*u))/(2*h), u@hartree(r,q), places=9)

    def test_exchange_correlation_potential_is_functional_derivative(self):
        rho = np.geomspace(1.e-10, 1.e6, 35)
        for model in ('x', 'lda'):
            eps, v = local_xc(rho, model)
            self.assertTrue(np.all(eps < 0.))
            step = 1.e-5*rho
            plus, minus = [s*local_xc(s, model)[0] for s in (rho+step, rho-step)]
            np.testing.assert_allclose((plus-minus)/(2*step), v, atol=2.e-11, rtol=1.e-8)
            np.testing.assert_allclose(local_xc(np.zeros(3), model), np.zeros((2, 3)))

    def test_neutral_density_screening_and_nist_lda(self):
        for z, ref in [(2, -.570425), (26, -254.225505), (41, -673.762530)]:
            with self.subTest(z=z):
                a = solve(z, model='lda')
                self.assertTrue(a.converged)
                self.assertLess(a.residual, 1.e-7)
                self.assertLess(abs(a.eps_1s/ref-1), 1.e-5)
                q = a.weights*4*np.pi*a.r**2 * a.density
                self.assertAlmostEqual(float(q.sum()), z, places=10)
                v = -z/a.r + hartree(a.r, q) + local_xc(a.density, 'lda')[1]
                np.testing.assert_allclose(a.v, v, atol=1.e-7, rtol=0.)
                self.assertLess(abs(a.r[-1]*a.v[-1]), 1.e-4)
                self.assertGreater(a.u1s[0], 0.)

    def test_refuses_to_call_unconverged_atom_converged(self):
        a = solve(26, n=480, maxiter=1)
        self.assertFalse(a.converged)
        self.assertEqual(a.iterations, 1)
        self.assertGreater(a.residual, 1.e-3)

    def test_rejects_unspecified_configuration_or_bad_mesh(self):
        for kwargs in (dict(Z=0), dict(Z=-1), dict(Z=26.5), dict(Z=98),
                       dict(Z=1, n=1), dict(Z=1, rmax=0.), dict(Z=1, tol=np.nan),
                       dict(Z=1, maxiter=0), dict(Z=2, model='test')):
            with self.assertRaises(ValueError):
                solve(**kwargs)

    def test_hole_keeps_all_other_subshells_and_loses_exact_charge(self):
        base = solve(26, model='lda', n=800)
        for hole in (0., .5, 1.):
            a = solve(26, model='lda', n=800, core_hole=hole)
            self.assertTrue(a.converged)
            self.assertEqual(a.occupations, {**base.occupations, '1s': 2.-hole})
            self.assertEqual(a.core_hole, hole)
            q = 4*np.pi*a.weights*a.r**2*a.density
            self.assertAlmostEqual(q.sum(), 26.-hole, places=9)
            self.assertAlmostEqual(a.r[-1]*a.v[-1], -hole, places=4)
            if hole == 0.:
                np.testing.assert_array_equal(base.v, a.v)
            else:
                self.assertLess(a.eps_1s, base.eps_1s)
                self.assertGreater(a.total_energy, base.total_energy)

    def test_no_hole_for_one_electron_or_invalid_fraction(self):
        for kw in (dict(Z=1, core_hole=1.), dict(Z=2, model='bare', core_hole=.5),
                   dict(Z=29, core_hole=-1.), dict(Z=2, core_hole=.1)):
            with self.assertRaises(ValueError):
                solve(**kw)

    def test_relaxed_vs_frozen_and_occupation_integral(self):
        from experiments.relaxation_check import compare_states
        report = compare_states(22, 'lda', n=800)
        self.assertGreater(report['frozen_removal_eV'], report['delta_scf_eV'])
        self.assertGreater(report['delta_scf_eV'], report['initial_eV'])
        self.assertLess(abs(report['simpson_minus_delta_eV']), .02)
        self.assertLess(abs(report['transition_state_eV']-report['delta_scf_eV']), 1.)
