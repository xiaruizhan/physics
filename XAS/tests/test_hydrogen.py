"""Independent analytic and numerical tests for the hydrogenic XAS baseline."""
import unittest

import numpy as np

from src.hydrogen import (
    HARTREE_TO_EV,
    analytic_1s_2p,
    analytic_energy,
    finite_box_solution,
    green_response,
    oscillator_strength_from_dipole,
    trk_sum, radial_hamiltonian, static_polarizability, run_benchmark,
)


class TestHydrogenAnalytic(unittest.TestCase):
    def test_hydrogenic_energy_and_transition(self):
        self.assertAlmostEqual(analytic_energy(1), -0.5, places=14)
        self.assertAlmostEqual(analytic_energy(2), -0.125, places=14)
        line = analytic_1s_2p()
        self.assertAlmostEqual(line["transition_energy"], 0.375, places=14)
        self.assertAlmostEqual(line["transition_energy_ev"], 0.375 * HARTREE_TO_EV, places=12)

    def test_lyman_alpha_oscillator_strength_convention(self):
        line = analytic_1s_2p()
        # f=0.4161967 is the isotropic strength summed over the three 2p
        # magnetic substates.  For fixed z polarization, only m=0 contributes
        # and the factor is 2 rather than the orientation-averaged 2/3.
        self.assertAlmostEqual(line["oscillator_strength_total"], 0.4161967179799827, places=13)
        self.assertAlmostEqual(line["oscillator_strength_single_m"],
                               line["oscillator_strength_total"] / 3.0, places=13)

    def test_invalid_analytic_inputs_fail(self):
        with self.assertRaises(ValueError):
            analytic_energy(0)
        with self.assertRaises(ValueError):
            analytic_energy(1, 0)
        with self.assertRaises(ValueError):
            finite_box_solution(n_points=1)


class TestHydrogenFiniteBox(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.result = finite_box_solution(rmax=60.0, n_points=800)

    def test_ground_and_2p_bound_energies(self):
        self.assertLess(abs(self.result.ground_energy - analytic_energy(1)), 8.0e-4)
        self.assertLess(abs(self.result.p2_energy - analytic_energy(2)), 3.0e-5)
        self.assertGreater(self.result.p2_energy, self.result.ground_energy)

    def test_line_strength_converges_to_analytic_value(self):
        target = analytic_1s_2p()["oscillator_strength_total"]
        self.assertLess(abs(self.result.line_strength - target), 1.1e-3)

    def test_grid_states_are_normalized(self):
        self.assertAlmostEqual(float(np.sum(self.result.ground_vector**2) * self.result.dr), 1.0, places=10)
        self.assertAlmostEqual(float(np.sum(self.result.p2_vector**2) * self.result.dr), 1.0, places=10)

    def test_finite_box_trk_sum_is_close_to_one(self):
        # This is the z-polarized TRK sum over all finite-box l=1 states.
        # Positive-energy states are pseudostates and are not a continuum
        # calculation.  The finite difference sum should approach one with h.
        self.assertLess(abs(self.result.trk_sum - 1.0), 2.0e-3)

    def test_retarded_pole_response(self):
        line = self.result.transition_energy
        response_at_pole = green_response(self.result, np.array([line]), eta=2.0e-3)[0]
        off_pole = green_response(self.result, np.array([line + 0.2]), eta=2.0e-3)[0]
        self.assertGreater(response_at_pole, 10.0 * off_pole)
        continuum = green_response(self.result, np.array([0.5]), eta=2.0e-2, continuum_only=True)[0]
        self.assertGreater(continuum, 0.0)

    def test_oscillator_strength_helper_has_explicit_convention(self):
        value = oscillator_strength_from_dipole(self.result.transition_energy,
                                                self.result.dipole_z,
                                                polarization="z")
        self.assertAlmostEqual(value, self.result.line_strength, places=14)
        with self.assertRaises(ValueError):
            oscillator_strength_from_dipole(1.0, 1.0, polarization="unknown")


    def test_response_against_direct_solve(self):
        out = finite_box_solution(rmax=16.0, n_points=79)
        hp, radius, dr = radial_hamiltonian(1, 1.0, 16.0, 79)
        source = radius * out.ground_vector / np.sqrt(3.0)
        for w in (0.30, 0.375, 0.45, 0.58, 1.7):
            a = (w + out.ground_energy + 0.03j) * np.eye(79) - hp
            reference = -np.imag(np.vdot(source, np.linalg.solve(a, source))) * dr
            self.assertAlmostEqual(green_response(out, w, eta=0.03), reference, places=10)
        for eta in (0, -0.1, float("nan")):
            with self.assertRaises(ValueError):
                green_response(out, 0.42, eta=eta)

    def test_charge_scaling_with_hydrogenic_oxygen(self):
        hydrogen = finite_box_solution(rmax=40.0, n_points=199)
        ion = finite_box_solution(z=8.0, rmax=5.0, n_points=199)
        self.assertAlmostEqual(ion.transition_energy, 64 * hydrogen.transition_energy, places=10)
        self.assertAlmostEqual(abs(ion.dipole_z) * 8, abs(hydrogen.dipole_z), places=11)
        self.assertAlmostEqual(ion.line_strength, hydrogen.line_strength, places=11)
        self.assertAlmostEqual(static_polarizability(ion) * 8**4,
                               static_polarizability(hydrogen), places=10)

    def test_total_sum_is_not_bound_or_positive_poles_alone(self):
        positive = trk_sum(self.result, continuum_only=True)
        self.assertTrue(0.4 < positive < 0.5)
        self.assertLess(trk_sum(self.result) - positive, 0.6)
        u = self.result.ground_vector
        expected = (2.0 + self.result.dr * (u[1:] @ u[:-1])) / 3.0
        self.assertAlmostEqual(self.result.trk_sum, expected, places=10)
        self.assertAlmostEqual(static_polarizability(self.result), 4.5, delta=0.021)

    def test_report_distinguishes_controls(self):
        report = run_benchmark()
        self.assertTrue(report["passed"], report)
        self.assertFalse(report["eligible_for_material_ranking"])
        grid = report["fixed_radius"]
        rich = report["richardson"][-1]
        self.assertAlmostEqual(rich["line_strength"],
                               (4*grid[-1]["line_strength"] - grid[-2]["line_strength"])/3)
        self.assertLess(rich["transition_energy_error_ev"], 0.0003)
        self.assertLess(rich["line_strength_error"], 5e-6)
        with self.assertRaises(ValueError):
            green_response(self.result, np.ones((2, 2)))
        self.assertEqual(report["constants"]["hartree_ev"], 27.211386245981)
        self.assertGreater(report["metrics"]["small_box_strength_shift"], 0.1)
        self.assertGreater(report["metrics"]["min_grid_order"], 1.85)
        self.assertLess(report["metrics"]["box_24_to_40_strength_shift"], 1e-5)


if __name__ == "__main__":
    unittest.main()
