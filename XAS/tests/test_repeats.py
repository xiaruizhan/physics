"""Regression checks for conditional counting noise and LUCIA grouping."""
from dataclasses import replace
import json
from math import comb
from pathlib import Path
import unittest

import numpy as np

from src.repeats import compare, count_budget, parse, qualify, verify, contrast


HEADER = """# XAS / LUCIA / SOLEIL :
# Date : mer. 11 mars 2020
# TARGET : control
# Total number of scan(s) : 2
# Scan N : 1
# Horizontal : 3
# Vertical : 5
# Depth : 4
# Rotation : 0
# ROI_inf : 490
# ROI_sup : 525
# Start of this scan : 11:20:02
# End of this scan : 11:20:15
# Undulator Harmonic : 5   Offset : nan
# Undulator Polarization : 0
# Low pass filter angle () : 0.8 translation (m) : -354
# Monochromator Crystal : 1: Si 111
## 1 2470 2473 1 1
# Energy Io FY DeadTime FY_c TEY It Ctr4
2470 100 4 20 5 1 2 0
2471 100 8 20 10 1 3 0
2472 100 12 20 15 1 4 0
"""


def scans():
    second = (HEADER.replace('Scan N : 1','Scan N : 2').replace('11:20','11:21')
              .replace('100 4 20 5','200 8 20 10').replace('100 8 20 10','200 16 20 20')
              .replace('100 12 20 15','200 24 20 30'))
    return [parse(s,'S','K') for s in (HEADER,second)]


class RepeatTests(unittest.TestCase):
    def test_conditional_variance_exact_for_all_binomial_outcomes(self):
        n = 7
        e1, e2 = 2., 5.
        p = e2/(e1+e2)
        result = 0.
        for k in range(n+1):
            y = count_budget(*[np.array([a]) for a in [n-k,k,e1,e2]])
            result += comb(n,k)*p**k*(1-p)**(n-k)*y['pearson_mean']
        self.assertAlmostEqual(result,1)
        self.assertAlmostEqual(y['expected_mse'],n/(e1*e2))

    def test_no_alignment_or_fit_and_intensity_invariance(self):
        a,b = scans()
        self.assertEqual(qualify([b,a]),[])
        m = compare(a,b)
        self.assertGreater(m['fy_rms'],.6)
        self.assertEqual(m['response_rms'],0.)
        self.assertEqual(m['net_change'],0.)
        self.assertLess(m['excess_rel_mse'],0.)

    def test_misaligned_settings_same_target_and_duplicate_rejected(self):
        a,b = scans()
        self.assertIn('configuration',qualify([a,replace(b,configuration='changed')]))
        self.assertIn('identity',qualify([a,replace(b,location='other')]))
        self.assertIn('time',qualify([a,replace(b,start=a.start)]))
        self.assertIn('series',qualify([a,replace(b,number=1)]))
        self.assertIn('duplicate',qualify([a,replace(b,table=a.table)]))
        self.assertIn('edge',qualify([parse(HEADER,'Fe','K'),b]))

    def test_nonphysical_or_shifted_columns_are_rejected(self):
        for bad in ('2470 0 4 20 5','2470 100 4 100 5','2470 100 4 20 8',
                    '2470 100 -1 20 5','2470 100 4.5 20 5'):
            with self.assertRaises(ValueError):
                parse(HEADER.replace('2470 100 4 20 5',bad),'S','K')
        a,b = scans()
        data = b.table.copy()
        data[:,0] += .6
        self.assertIn('readback',qualify([a,replace(b,table=data)]))

    def test_drift_sign_and_zero_count(self):
        a,b = scans()
        y = b.table.copy()
        y[0,[2,4]] = 0
        b = replace(b,table=y)
        direct, reverse = compare(a,b), compare(b,a)
        self.assertAlmostEqual(direct['net_change'], -reverse['net_change'])
        self.assertAlmostEqual(direct['response_rms'], reverse['response_rms'])
        self.assertLess(direct['net_change'],0)

    def test_fixed_energy_contrast_preserves_scale_and_refuses_extrapolation(self):
        a,b = scans()
        self.assertAlmostEqual(contrast(a,(2470.,2472.)),.5)
        self.assertAlmostEqual(contrast(b,(2470.,2472.)),.5)
        self.assertIsNone(contrast(a,(2470.,2472.1)))

    def test_shared_prediction_bound_requires_identical_reported_energies(self):
        from src.repeats import shared_floor
        a,b = scans()
        t = b.table.copy()
        t[:,2] *= 2
        b = replace(b,table=t)
        y = np.array([s.table[:,2]/(s.table[:,1]*(1-s.table[:,3]/100)) for s in [a,b]])
        best = np.sqrt(np.mean((y-y.mean(axis=0))**2))/y.mean()
        self.assertAlmostEqual(shared_floor(a,b),best)
        t[:,0] += .001
        self.assertIsNone(shared_floor(a,b))

    def test_frozen_report(self):
        f = Path(__file__).resolve().parents[1]/'results'/'repeats.json'
        out = json.loads(f.read_text())
        verify(out)
        out['accepted_groups'] += 1
        with self.assertRaises(ValueError):
            verify(out)
