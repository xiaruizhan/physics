import copy
import unittest
import numpy as np
from experiments import resolved_check as rc


class Resolved(unittest.TestCase):
    def test_nested_angular_errors(self):
        y = np.array([[1.,2.,4.],[2.,1.,1.]])
        self.assertEqual(rc.peak(y),[1.,.5,0.])
        with self.assertRaises(ValueError):
            rc.peak(np.zeros((4,4)))
        with self.assertRaises(ValueError):
            rc.peak(np.ones(7))

    def test_archive(self):
        if not (rc.paths.ROOT/'results/resolved.json').is_file():
            self.skipTest('before high-order run')
        d = rc.paths._saved('resolved')
        rc.verify(d)
        for k,v in [('admission',True),('lmax',4),('energy_shift_eV',10.)]:
            with self.assertRaises(ValueError):
                rc.verify(dict(d,**{k:v}))
        report = copy.deepcopy(d)
        for part in ('whole','gap','above','below'):
            r = report['runs']['3639']['models']['l12'][part]
            r.update(mare=0.,bias=0.,mean_abs_log_error=0.)
        with self.assertRaises(ValueError):
            rc.verify(report)
        report = copy.deepcopy(d)
        report['runs']['3639']['models']['l3']['gap']['mare'] = 0.
        with self.assertRaises(ValueError):
            rc.verify(report)
