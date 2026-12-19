import copy
import unittest
from pathlib import Path

import numpy as np
from experiments import crystal_check as cc


class CrystalEvidence(unittest.TestCase):
    def test_regions_and_gain(self):
        x = np.array([-36.,-7.,5.,30.])+100.
        pred = np.array([3.,4.,5.,7.])
        row = cc.scores(x,pred,np.ones(4)*4.,100.,90.)
        self.assertEqual(row['gap']['rows'],1)
        self.assertAlmostEqual(row['whole']['mare'],.3125)
        self.assertAlmostEqual(row['log_step'],np.log(7./3.))
        with self.assertRaises(ValueError):
            cc.scores(x[:3],pred[:3],pred[:3],100.,90.)

    def test_commitments_if_present(self):
        if not (Path(__file__).parents[1]/'results/crystal.json').exists():
            self.skipTest('no recorded crystal experiment')
        obj = cc.paths._saved('crystal')
        cc.verify(obj)
        for key,val in [('fit_to_experiment',True),('admission','passed'),('energy_shift_eV',-7.)]:
            with self.assertRaises(ValueError):
                cc.verify(dict(obj,**{key:val}))
        for key,val in [('mare',.5),('bias',-.85),('rows',30)]:
            copy1 = copy.deepcopy(obj)
            copy1['runs']['3639']['models']['cluster']['whole'][key] = val
            with self.assertRaises(ValueError):
                cc.verify(copy1)
        copy2 = copy.deepcopy(obj)
        del copy2['runs']['3951']['models']['third_shell']
        with self.assertRaises(ValueError):
            cc.verify(copy2)
