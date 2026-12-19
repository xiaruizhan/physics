"""Portable controls for the PF numerical acceleration. No detector files."""
import json
from pathlib import Path
import tempfile
import unittest

import numpy as np

from src import fast_foil, rel_atom, spinor
from experiments import fast_pf


class FastFoil(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.work = tempfile.TemporaryDirectory(dir=fast_foil.scratch())
        cls.libs = fast_foil.compile_libraries(Path(cls.work.name))
        cls.native = fast_foil.load_library(cls.libs["fast"], fast=True)
        cls.reference = fast_foil.load_library(cls.libs["baseline"], fast=False)

    @classmethod
    def tearDownClass(cls):
        cls.work.cleanup()

    def test_inverse_iteration_and_nodes(self):
        g = rel_atom._Grid(26, 900, 1.e-9, 48., rel_atom.NIST_C)
        pot = g.potentials(np.zeros_like(g.r))
        for n, kappa in ((1, -1), (2, 1), (2, -2)):
            p = np.sqrt(g.weights)*g.r**n*np.exp(-26*g.r/n)
            state = (p/np.linalg.norm(p), np.zeros_like(g.mid), -.5*(26/n)**2)
            actual = fast_foil.bound(self.native, g, pot, n, kappa, state)
            expected = rel_atom._bound(g, pot, n, kappa, state)
            self.assertLess(abs(actual[-1] - expected[-1]), 1.e-8)
            for i in range(2):
                np.testing.assert_allclose(actual[i], expected[i], atol=1.e-8, rtol=0.)
            with self.assertRaises(ArithmeticError):
                fast_foil.bound(self.native, g, pot, n+1, kappa, state)

    def test_scf_and_disjoint_non_k_controls(self):
        # A different element and photon mesh from the timed task.
        atom = fast_foil.solve(self.native, 26, intervals=1200)
        ref = rel_atom.solve(26, intervals=1200, tol=1.e-10)
        self.assertTrue(atom.converged)
        self.assertLess(abs(atom.total_energy-ref.total_energy), 1.e-7)
        self.assertLess(abs(atom.charges.sum()-26), 1.e-8)
        x = np.array([6999.13, 7120.24, 7131.21, 7200.49, 7300.8])
        outer = fast_foil.outer(self.native, atom, x)
        direct = sum(spinor.outer_shells(self.reference.xas_spinor_v1, ref, x).values())
        np.testing.assert_allclose(outer, direct, rtol=2.e-5, atol=0.)
        with self.assertRaises(ValueError):
            fast_foil.outer(self.native, atom, np.array([0., 1.]))

    def test_bad_thresholds_and_energies(self):
        with self.assertRaises(ValueError):
            fast_foil.sections(self.native, 40, (100., 110.), np.array([99., 102.]))
        with self.assertRaises(ValueError):
            fast_foil.sections(self.native, 40, (100., 110.), np.array([100., np.nan]))
        with self.assertRaises(ValueError):
            fast_foil.solve(self.native, 40, intervals=10)

    def test_validation_disallows_shortcuts(self):
        x = np.array([1., 2., 3.])
        self.assertEqual(fast_pf.max_rel(x, x.copy()), 0.)
        for bad in (x[:-1], x * np.nan, -x):
            with self.assertRaises(ValueError):
                fast_pf.max_rel(x, bad)
        for field, tol in fast_pf.LIMITS.items():
            d = dict.fromkeys(fast_pf.LIMITS, 0.)
            d[field] = tol*1.001
            with self.assertRaises(ValueError):
                fast_pf.require_accuracy(d)

    def test_paired_ratio_and_order(self):
        samples = []
        for mode in fast_pf.ORDER:
            wall = 4. if mode == "baseline" else 2.
            samples.append(dict(mode=mode, wall_s=wall, cpu_s=1., scf_s=.3, continuum_s=.2,
                                peak_rss_MiB=100., host_busy_fraction=.2, load_average_1min=3.))
        result = fast_pf._stats(samples)
        self.assertEqual(result["wall_speedup"], 2.)
        self.assertEqual(result["faster_pairs"], 10)
        self.assertEqual(result["paired_speedups"], [2.]*10)
        self.assertEqual(fast_pf.ORDER[:4], ("baseline", "fast", "fast", "baseline"))

    def test_report_contract(self):
        path = Path(__file__).resolve().parents[1]/"results/fast_pf.json"
        report = json.loads(path.read_text())
        fast_pf.verify(report)
        for field, value in (("rows", 427), ("is_feff_benchmark", True), ("uses_saved_prediction", True)):
            with self.assertRaises(ValueError):
                fast_pf.verify(dict(report, **{field: value}))
        report["samples"][0]["wall_s"] *= 1.1
        with self.assertRaises(ValueError):
            fast_pf.verify(report)


if __name__ == '__main__':
    unittest.main()
