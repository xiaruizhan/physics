import unittest
import numpy as np
from src.energy import GRID, assess, axes, norm, on_grid, preedge, summarize, compare_replicas


def table():
    e = np.arange(-20., 61.)
    return np.array([7100 + e, e - 3, np.sign(e)*np.sqrt(abs(e)/3.81),
                     np.ones_like(e), e*0+.99, e*0+.01]).T


class TestEnergy(unittest.TestCase):
    def test_identity_and_separate_axes(self):
        meta, x = axes(table(), -3, 7097)
        self.assertEqual(meta['k0_eV'], 7100.)
        self.assertEqual(meta['offset_eV'], 3.)
        self.assertEqual([v[20] for v in x.values()], [3., 0., -3.])
        for a in x.values():
            np.testing.assert_allclose(on_grid(a, table()[:, 3]), 1)

    def test_reject_ambiguous_output(self):
        for i, j, d in [(20,2,.1),(10,0,1.),(0,1,.1),(10,2,.5),(10,4,.005),(25,5,np.nan)]:
            a=table()
            a[i,j] += d
            with self.assertRaises(ValueError):
                axes(a,-3,7097)
        with self.assertRaises(ValueError):
            axes(table(),0,7097)

    def test_no_clipping_or_aliasing(self):
        for x in (GRID+.01, GRID-.01, GRID[::-1]):
            with self.assertRaises(ValueError):
                on_grid(x,x)
        with self.assertRaises(ValueError):
            norm(np.zeros(121))
        with self.assertRaises(ValueError):
            compare_replicas([{'x': GRID}, {'x': GRID+1e-6}, {'x': GRID}])
        with self.assertRaises(ValueError):
            compare_replicas([{'x': GRID}])

    def test_preedge_and_metrics(self):
        e=np.arange(-100.,101.)
        mu=.1*e+2+np.heaviside(e,1)*(1+e/40)
        v=preedge(e,mu)
        np.testing.assert_allclose(v,norm(1+GRID/40))
        np.testing.assert_allclose(preedge(e,3*mu+5), v,atol=1e-12)
        m=assess(v,{'first':v,'second':v})
        self.assertEqual(m['mae'],0)
        self.assertEqual(m['slope_mae_per_eV'],0)
        self.assertAlmostEqual(m['centroid_bias_eV'],0)

    def test_material_weight_is_independent_of_scan_count(self):
        m=summarize([{'mae': 1., 'scans':{'a':1,'b':1}}, {'mae':0.,'scans':{'c':0}}])
        self.assertEqual(m, .5)
