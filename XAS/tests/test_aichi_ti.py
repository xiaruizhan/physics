"""Portable acquisition checks using synthetic angles, counts and metadata."""
import json
from pathlib import Path
import unittest

import numpy as np

from experiments.aichi_ti import (
    bragg, inverse_bragg, foil_grid, prepare, validate_columns, validate_sample, verify,
)


class AichiChecks(unittest.TestCase):
    def setUp(self):
        self.a = np.array([[25.,25.,.02,12.,6.,3.],[24.,24.,.02,12.,6.,3.],
                           [23.,23.,.03,18.,6.,4.],[22.,22.,.02,12.,5.,4.]])
        self.cols = [dict(name=n,unit=u,type='raw' if i<3 else 'processed',
                          additional_data='Uncalibrated' if i<3 else 'Offset subtracted',
                          detection='transmission') for i,(n,u) in enumerate(
                            zip(('deg','obs_deg','dwell','I0','I1','I2(Ref)'),
                                ('deg','deg','sec','count','count','count'),strict=True))]

    def test_bragg_one_angle_and_roundtrip(self):
        self.assertAlmostEqual(float(bragg(30.,2.)),6199.20992166,places=7)
        self.assertTrue(np.allclose(inverse_bragg(bragg(self.a[:,1],3.13553),3.13553),self.a[:,1]))
        for angle in [0.,-10.,91.,np.nan]:
            with self.assertRaises(ValueError):
                bragg(angle,3.)

    def test_uses_observed_angle_and_preserves_charge_packets(self):
        self.a[:,1] -= .1
        s = prepare(self.a,3.13553)
        self.assertTrue((s.energy_eV>s.command_eV).all())
        self.assertEqual(s.duplicate_steps,1)
        self.assertEqual(len(s.i0),4)
        self.assertEqual(s.i0[0],12.)
        self.assertAlmostEqual(s.mu[0],np.log(2.))
        self.assertAlmostEqual(s.foil_mu[2],np.log(1.5))
        self.assertTrue(np.allclose(s.i0*np.exp(-s.mu),s.it))

    def test_no_reverse_scan_or_zero_signals(self):
        for j in [2,3,4,5]:
            b = self.a.copy()
            b[1,j] = 0
            with self.assertRaises(ValueError):
                prepare(b,3.)
        with self.assertRaises(ValueError):
            prepare(self.a[::-1],3.)

    def test_already_subtracted_and_incorrect_column_order(self):
        validate_columns(self.cols)
        self.cols[3]['additional_data']='uncorrected'
        with self.assertRaises(ValueError):
            validate_columns(self.cols)
        self.cols[3]['additional_data']='Offset subtracted'
        self.cols[3],self.cols[4] = self.cols[4],self.cols[3]
        with self.assertRaises(ValueError):
            validate_columns(self.cols)

    def test_product_code_must_match(self):
        m = dict(chemical_formula='TiO2',supplier='Koujundo',model_number='TIO17PB',
                 create_time='2020-05-26',shape=dict(type='pellet',
                 size=dict(type='thickness',value=.5,unit='mm')),
                 condition=dict(temperature=dict(value=25,unit='℃')))
        validate_sample(m,'anatase')
        with self.assertRaises(ValueError):
            validate_sample(m,'rutile')
        m['shape']['size']['unit']='μm'
        with self.assertRaises(ValueError):
            validate_sample(m,'anatase')

    def test_no_extrapolation_or_hidden_deduplication(self):
        s = prepare(self.a, 2.)
        with self.assertRaises(ValueError):
            foil_grid(s)
        self.a[:, 1] = [26., 24., 24., 22.]
        s = prepare(self.a, 3.13553)
        self.assertEqual(len(s.energy_eV), 4)
        with self.assertRaises(ValueError):
            foil_grid(s)

    def test_negative_log_readings_are_preserved(self):
        self.a[0, 4] = 24.
        s = prepare(self.a, 3.13553)
        self.assertAlmostEqual(s.mu[0], -np.log(2.))

    def test_rejects_overclaims_and_inconsistent_time(self):
        path = Path(__file__).resolve().parents[1] / 'results/aichi_ti.json'
        for field in ['absolute_calibration_verified', 'fit_or_shift_applied', 'same_lot_xrd']:
            r = json.loads(path.read_text())
            r[field] = True
            with self.assertRaises(ValueError):
                verify(r)
        r = json.loads(path.read_text())
        r['samples']['rutile']['elapsed_s'] = 10.
        with self.assertRaises(ValueError):
            verify(r)
        r = json.loads(path.read_text())
        r['diluent_mass_fraction'] = 0.
        with self.assertRaises(ValueError):
            verify(r)

    def test_report(self):
        r = json.loads((Path(__file__).resolve().parents[1]/'results/aichi_ti.json').read_text())
        verify(r)
        r['samples']['rutile']['product']='TIO17PB'
        with self.assertRaises(ValueError):
            verify(r)
