import unittest
from copy import deepcopy

from experiments import absorber_check as check


class Trial(unittest.TestCase):
    def test_all_scans_and_both_windows(self):
        runs = {str(s):dict(models={k:{p:dict(mare=1. if k=='host' else .99)
                for p in ('whole','above')} for k in ('host','d')}) for s in check.cc.SCANS}
        self.assertTrue(check.better(runs))
        runs['3919']['models']['d']['above']['mare'] = 1.
        self.assertFalse(check.better(runs))
        runs.pop('3919')
        self.assertRaises(ValueError,check.better,runs)

    def test_reference_and_boundaries(self):
        report = check.paths._saved('absorber')
        check.verify(report)
        for field,value in [('admission',True),('energy_shift_eV',4.),
                            ('primary','p'),('all_improved',not report['all_improved'])]:
            with self.assertRaises(ValueError):
                check.verify(dict(report,**{field:value}))
        for path in [('runs','3639','models','host','above','mare'),
                     ('runs','3921','models','d','whole','mare'),
                     ('runs','3951','models','ion','below','rows'),
                     ('physics','Nb','fields','d','sphere_electrons_delta'),
                     ('physics','Zr','fields','p','max_residual')]:
            d = deepcopy(report)
            item = d
            for key in path[:-1]:
                item = item[key]
            item[path[-1]] += 12
            with self.assertRaises(ValueError):
                check.verify(d)
