import unittest
import numpy as np
from src import foil_cluster as fc, rel_atom, spinor, scattering


class FoilCluster(unittest.TestCase):
    def test_lifetime_step_and_missing_weight(self):
        x = np.array([-10.,0.,2.,17.])
        edges = np.linspace(0.,41.,151)
        p = fc.broaden(x,edges,np.ones(len(edges)-1),4.)
        expected = (np.arctan((41.-x)/2.)-np.arctan(-x/2.))/np.pi
        np.testing.assert_allclose(p,expected,atol=1.e-14)
        self.assertLess(p[1],.5)
        for bad in (edges[::-1], edges[:-1], edges*np.nan):
            with self.assertRaises(ValueError):
                fc.broaden(x,bad,np.ones(len(edges)-1),4.)

    def test_strength_conservation_over_whole_line(self):
        x = np.linspace(-1000.,1000.,40001)
        y = fc.broaden(x,[0.,1.,4.],[3.,1.],1.)
        self.assertLess(abs(np.trapezoid(y,x)-6.),.002)

    def test_atom_limit_and_continuity(self):
        a = rel_atom.solve(41)
        e = np.array([.25,3.,30.,100.])
        with spinor.build_kernel() as lib:
            w,t,d = fc.match(lib,a,e,46.,2)
            self.assertEqual(set(t),{-1,1,-2,2,-3})
            for s in t.values():
                np.testing.assert_allclose(abs(1.+2.*s),1.,atol=1.e-13)
            old = spinor.partial(lib,a,'1s1/2',18975.+e,18975.)
            free = fc.single(d)
            direct = scattering.Cluster(*scattering.geometry(41,0),2).strength(w,t,d)
            np.testing.assert_allclose(free,direct,rtol=1.e-10)
            np.testing.assert_allclose(fc.cross_section(18975.+e,free),old,rtol=2.e-11)

    def test_invalid_intervals_and_response(self):
        for w in [0.,-1.,np.inf]:
            with self.assertRaises(ValueError):
                fc.broaden([1.],[0.,1.],[1.],w)
        for y in [[-1.],[np.nan]]:
            with self.assertRaises(ValueError):
                fc.broaden([1.],[0.,1.],y,4.)
        with self.assertRaises(ValueError):
            fc.cross_section([0.],[.33])

    def test_grid_preserves_partition(self):
        for step in [.25,.125]:
            x = fc.cells(step)
            self.assertTrue((np.diff(x)>0.).all())
            self.assertTrue({0.,160.,240.,800.,1200.,20000.}.issubset(x))


if __name__=='__main__':
    unittest.main()
