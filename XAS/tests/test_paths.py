"""Synthetic controls only. No raw archive is needed for these tests."""
from copy import deepcopy
import json
from pathlib import Path
import unittest
import numpy as np

from experiments.paths_check import closure, summarize, verify


class TestPaths(unittest.TestCase):
    def setUp(self):
        self.x = np.arange(1., 16.)
        self.t = np.exp(-.15-.75*(self.x >= 7.))
        self.up = np.linspace(12., 38., len(self.x))
        self.a = (self.x, np.ones_like(self.x), 2.*self.t, 6.*self.t)

    def compute(self, t, model=None):
        return closure(self.a, (self.x, self.up, self.up*3.*t), self.t if model is None else model)

    def test_identical_transmission_removes_edge_but_not_gain(self):
        result = self.compute(self.t)
        np.testing.assert_allclose(result['C'], np.log(2.))
        np.testing.assert_allclose(result['P'], -np.log(2.))
        np.testing.assert_allclose(result['M'], 0., atol=1.e-14)
        shifted = self.compute(.9*self.t)
        np.testing.assert_allclose(shifted['C']-result['C'], -np.log(.9))
        self.assertLess(np.ptp(shifted['C']), 1.e-14)

    def test_mismatched_foil_is_visible_in_closure(self):
        result = self.compute(self.t**1.2)
        self.assertAlmostEqual(np.ptp(result['C']), .15)
        self.assertAlmostEqual(np.ptp(result['M']), .15)

    def test_shared_energy_error_is_invisible_to_closure(self):
        result = self.compute(self.t, np.exp(-.15-.75*(self.x >= 5.)))
        self.assertLess(np.ptp(result['C']), 1.e-14)
        self.assertAlmostEqual(np.ptp(result['M']), .75)
        self.assertAlmostEqual(np.ptp(result['P']), .75)
        self.assertAlmostEqual(summarize(result)['lower_bound_P'], .75)

    def test_broad_band_and_upstream_filter_do_not_commute(self):
        # Two photon energies per setting. The same foil T and gains but a
        # different upstream sample change the effective weighting in the band.
        t = np.array([[.9, .9], [.9, .3], [.3, .3]])
        sample = np.array([[1., 1.], [.9, .1], [.1, .1]])
        y = np.ones(3)
        x = np.arange(1., 4.)
        result = closure((x, y, t.mean(1), t.mean(1)),
                         (x, sample.mean(1), (sample*t).mean(1)), t.mean(1))
        expected = [0., np.log(.6/.84), 0.]
        np.testing.assert_allclose(result['C'], expected, atol=1.e-14)

    def test_interpolation_noncommutation_retains_native_grid(self):
        y = np.ones(3)
        x = np.array([1., 2., 3.])
        u = np.array([1., 2., 3.])
        b = np.array([2., 4., 6.])
        z = np.array([1., 1.5, 2.8, 3.])
        out = closure((x, y, u, u*b), (z, np.ones(4), np.ones(4)), np.ones(4))
        self.assertEqual(len(out['C']), 4)
        self.assertAlmostEqual(out['C'][1], np.log(4.5))
        self.assertAlmostEqual(out['C_direct'][1], np.log(5.))
        np.testing.assert_allclose(out['C']+out['P'], out['M'], atol=1.e-14)

    def test_invalid_inputs_never_drop_points(self):
        for bad in [self.t*0., -self.t, self.t*np.nan, self.t[:-1]]:
            with self.assertRaises(ValueError):
                self.compute(bad)
        for energies in [self.x+1., self.x[::-1], np.ones(len(self.x))]:
            with self.assertRaises(ValueError):
                closure(self.a, (energies, self.up, self.up), self.t)

    def test_published_summaries_have_independent_guards(self):
        path = Path(__file__).resolve().parents[1]/'results/paths.json'
        report = json.loads(path.read_text())
        verify(report)
        for key, value in [('eligible_for_material_ranking', True), ('fit_to_experiment', True),
                           ('independent_validation', True), ('passed', False)]:
            bad = deepcopy(report)
            bad[key] = value
            with self.assertRaises(ValueError):
                verify(bad)
        for path, value in [
            (['Zr','source_sha256','3951'], 'changed'),
            (['Nb','targets','3921','near_edge','rows'], 425),
            (['Zr','targets','3951','near_edge','C','mean'], 1.e8),
            (['Nb','targets','3922','near_edge','bands','gap','rows'], 0),
            (['Zr','targets','3951','far_edge','MARE'], 0.),
        ]:
            bad = deepcopy(report)
            row = bad['cases']
            for k in path[:-1]:
                row = row[k]
            row[path[-1]] = value
            with self.assertRaises(ValueError):
                verify(bad)
