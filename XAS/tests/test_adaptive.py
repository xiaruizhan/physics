import copy
import unittest
import numpy as np
from experiments import adaptive_check as a


class Adaptive(unittest.TestCase):
    def test_branch_by_mechanics(self):
        k = np.array([.05,1.,1.01,3.1])
        np.testing.assert_array_equal(a.choose(k,3.,0),[3,3,4,10])
        np.testing.assert_array_equal(a.choose(k,3.,1),[3,4,5,11])
        for bad in [np.zeros(1),[5.],[np.inf]]:
            with self.assertRaises(ValueError):
                a.choose(bad,3.,0)

    def test_sparse_points(self):
        x = np.arange(.125,160.,.25)
        self.assertEqual(a.used(x).sum(),10)
        self.assertEqual(a.used(x)[0],True)
        self.assertEqual(a.used(x)[1],False)

    def test_summary(self):
        if (a.paths.ROOT/'results/adaptive.json').exists():
            d = a.paths._saved('adaptive')
            a.verify(d)
            with self.assertRaises(ValueError):
                a.verify(dict(d,speedup=100.))
            for k in ('new','order_counts'):
                doc = copy.deepcopy(d)
                row = doc['physics']['Nb']['nominal']
                row[k] = ([0]*9+[640]) if k=='order_counts' else dict(points=630,maximum=.001,violations=0)
                with self.assertRaises(ValueError):
                    a.verify(doc)
