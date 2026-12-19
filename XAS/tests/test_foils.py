"""Synthetic controls, and aggregate checks that do not require the spectra."""
import copy
import json
from pathlib import Path
import unittest

import numpy as np

from experiments.foils_check import (attenuation, bragg, counts, double_ratio,
                                      jump, predict_ref, transfer_guard)


class FoilTests(unittest.TestCase):
    def test_observed_angle_and_offset(self):
        self.assertAlmostEqual(bragg(np.array([30.]), 3.)[0], 12398.41984332/3.)
        cols = [{'name': n, 'unit': 'count', 'type': 'processed',
                 'additional_data': 'Offset subtracted', 'detection': 'transmission',
                 'reference_to_detector': i}
                for n, i in zip(('I0','I1','I2(Ref)'), ('I0','I1','I2'))]
        arr = np.array([[100., 20., 15.]])
        np.testing.assert_array_equal(counts(cols, arr), arr)
        for k, v in [('name','I0'), ('unit','nA'), ('additional_data','unclear'),
                     ('reference_to_detector','I0')]:
            bad = copy.deepcopy(cols)
            bad[1][k] = v
            with self.assertRaises(ValueError):
                counts(bad, arr)
        with self.assertRaises(ValueError):
            counts(cols, -arr)

    def test_table_keeps_edge_discontinuous(self):
        e = np.array([18985.59, 18985.61, 20000.])
        t = attenuation('Nb', e, 12.7)
        np.testing.assert_allclose(t, np.exp(-8.57*12.7e-4*np.array([14.09,87.84,77.12])),
                                   rtol=3e-6)
        np.testing.assert_allclose(t*t, attenuation('Nb', e, 25.4))
        for x in [0., -1., float('nan')]:
            with self.assertRaises(ValueError):
                attenuation('Nb', e, x)
        for x in [14500., 21000., float('nan')]:
            with self.assertRaises(ValueError):
                attenuation('Nb', np.array([x]), 12.7)

    def test_pairing_must_fail_closed(self):
        anchor = dict(beamline='BL5S1', time='2022-08-19 09:58:13.000',
                      offset_header=[1.,2.,3.], sample='Nb', reference=None,
                      sample_um=12.7, reference_um=None, electronics='same',
                      spacing_A=3.13553, dwell_s=.0283)
        target = dict(anchor, time='2022-08-19 10:03:13.000',
                      sample='NbO', reference='Nb', sample_um=None, reference_um=12.7)
        transfer_guard(anchor, target)
        for key, val in [('beamline','BL9A'), ('time','2022-08-19 10:58:13.000'),
                         ('offset_header',[1.,2.,4.]), ('reference_um',None),
                         ('reference','Fe'), ('electronics','other')]:
            with self.assertRaises(ValueError):
                transfer_guard(anchor, dict(target, **{key:val}))
        with self.assertRaises(ValueError):
            transfer_guard(dict(anchor, reference='Nb'), target)

    def test_conditional_prediction_has_no_target_output_input(self):
        e = np.array([1., 2., 3.])
        est = predict_ref(e, np.array([2., 3., 4.]), np.array([1., 1.5, 2.]),
                          e, np.array([10., 8., 6.]), np.array([.9, .8, .5]))
        np.testing.assert_allclose(est, [4.5,3.2,1.5])
        np.testing.assert_allclose(double_ratio(est, np.array([10.,8.,6.]), .5),
                                   [.9, .8, .5])
        for x in (e+1, e[::-1], np.array([1., 1., 2.])):
            with self.assertRaises(ValueError):
                predict_ref(e, e, e, x, e, np.ones_like(e))

    def test_no_missing_band_or_implicit_gain(self):
        e=np.array([-85.,-45.,45.,85.])
        self.assertAlmostEqual(jump(e, np.array([3.,3.,5.,5.]), 0), 2.)
        with self.assertRaises(ValueError):
            jump(e, e, 9000.)

    def test_public_summary(self):
        data=json.loads((Path(__file__).resolve().parents[1]/'results'/'foils.json').read_text())
        self.assertFalse(data['sample_counts_validated'])
        self.assertFalse(data['independent_blind_test'])
        self.assertEqual(len(data['records']), 12)
        self.assertEqual(len({r['sha256_data'] for r in data['records'].values()}), 12)
        self.assertFalse(any('Users/' in str(r) for r in data['records'].values()))
        for r in data['main_arm'].values():
            self.assertIsNone(r['predicted_I1'])
        self.assertGreater(data['pf_copper']['PF6_jump_BL9C_over_BL9A'], 2.9)
        self.assertEqual(set(data['nb_reference']), {'3921','3918','3922','3919'})
        for r in data['nb_reference'].values():
            self.assertGreater(r['anchor_window']['signed_mean_relative_error'], .05)
            self.assertLess(r['anchor_window']['signed_mean_relative_error'], .08)
