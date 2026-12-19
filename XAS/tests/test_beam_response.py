"""Counterexamples for passbands and conditional-channel identifiability."""
import json
import math
import unittest
from pathlib import Path
import numpy as np

from src import beam_response as b


class BeamTest(unittest.TestCase):
    def test_same_upstream_different_downstream(self):
        # Two unresolved incident colors have the same integrated upstream signal.
        first = np.array([90., 10.])
        second = np.array([10., 90.])
        t = np.array([.1, .9])
        self.assertEqual(first.sum(), second.sum())
        self.assertAlmostEqual(first @ t / first.sum(), .18)
        self.assertAlmostEqual(second @ t / second.sum(), .82)
        # Both must survive, including when the nominal energy is repeated.
        lo, hi = b.support([4., 6.], t, [5., 5.], [1., 1.])
        np.testing.assert_allclose(lo, .1)
        np.testing.assert_allclose(hi, .9)

    def test_integrate_intensity_before_log(self):
        # Odd slope averages to the midpoint independent of width.
        e = np.array([1., 4., 5., 5.01, 8., 10.])
        t = .1 * e
        q = [5., 5., 6.]
        widths = [0., .3, .6]
        eff, logfirst = b.gaussian(e, t, q, widths)
        np.testing.assert_allclose(eff, [.5, .5, .6], rtol=1.e-13)
        self.assertEqual(logfirst[0], .5)
        self.assertTrue(np.all(logfirst[1:] < eff[1:]))
        # V-shaped transmission: expectation of a truncated half-normal.
        eff, _ = b.gaussian([2., 5., 8.], [1., .4, 1.], [5.], [math.sqrt(2*math.log(2))])
        expected = .4 + .1 * math.sqrt(2/math.pi) * (1-math.exp(-18)) / math.erf(6/math.sqrt(2))
        self.assertAlmostEqual(eff[0], expected, places=13)

    def test_boxes_include_clipped_endpoints_and_internal_extrema(self):
        lo, hi = b.support([1., 2., 4.], [.3, 1., .6], [2., 3.], [.5, .1])
        np.testing.assert_allclose(lo, [.65, .78])
        np.testing.assert_allclose(hi, [1., .82])
        low, high = b.support([1., 4.], [.3, .3], [2.], [.1], leakage=.01)
        np.testing.assert_allclose(low, [.297])
        np.testing.assert_allclose(high, [.307])

    def test_independent_transfer_and_gain_infeasibility(self):
        # With an unknown gain on the entire scan one can still rule out a shape.
        lo, hi = b.transfer([100., 100.], ([.4, .4], [.5, .5]), ([.5, .5], [.8, .8]))
        np.testing.assert_allclose(lo, 50.)
        np.testing.assert_allclose(hi, 100.)
        d = b.incompatibility([25., 200.], lo, hi)
        self.assertEqual(d['outside'], 2)
        self.assertAlmostEqual(d['mare_floor'], .75)
        self.assertAlmostEqual(d['common_gain_max_abs_log_floor'], math.log(2.))
        d = b.incompatibility([25., 45.], lo, hi)
        self.assertAlmostEqual(d['common_gain_max_abs_log_floor'], 0.)
        self.assertGreater(d['mare_floor'], 0.)

    def test_gain_shape_floor_resists_one_outlier_and_unit_changes(self):
        # Three identical response ratios and a factor exp(1) outlier.
        ratios = np.array([1.,1.,1.,math.e])
        for scale in [1., 17., 1.e-5]:
            d = b.incompatibility(scale*ratios, np.ones(4), np.ones(4))
            self.assertAlmostEqual(d['common_gain_max_abs_log_floor'], .5)
            self.assertAlmostEqual(d['common_gain_mean_abs_log_floor'], .25)
        # Partly overlapping intervals do not all exclude a shared gain.
        d = b.incompatibility([1., 1., 1.], [.3, .5, .2], [1., 2., .8])
        self.assertAlmostEqual(d['common_gain_mean_abs_log_floor'], 0.)

    def test_no_extrapolation_no_invalid_evidence(self):
        for f in (b.gaussian, b.support):
            for e, t, x, w in (([1., 1.], [.2, .3], [1.], [0.]), ([1., 5.], [.2, .3], [1.], [1.]),
                               ([1., 5.], [.2, 1.3], [2.], [.1]), ([1., 5.], [.2, .3], [2.], [-.1]),
                               ([1., 5.], [.2, .3], [2., 3.], [.1]), ([1., 5.], [.2, .3], [2.], [np.nan])):
                with self.assertRaises(ValueError):
                    f(e, t, x, w)
        with self.assertRaises(ValueError):
            b.transfer([1.], ([.2], [.1]))
        with self.assertRaises(ValueError):
            b.incompatibility([0.], [.1], [.2])

    def test_public_evidence_cannot_drop_rows_or_gain_independence(self):
        from experiments import beam_check
        path = Path(beam_check.__file__).resolve().parents[1]/'results/beam_check.json'
        data = json.loads(path.read_text())
        self.assertTrue(beam_check.verify(data))
        for key, value in [('rows',427), ('point_mare',0.), ('gaussian_mare',-1.)]:
            other = json.loads(path.read_text())
            other['targets']['3639']['near_edge'][key] = value
            with self.assertRaises(ValueError):
                beam_check.verify(other)
        data['measured_passband'] = True
        with self.assertRaises(ValueError):
            beam_check.verify(data)


if __name__ == '__main__':
    unittest.main()
