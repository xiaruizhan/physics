import unittest
import numpy as np
from src import metal, rel_atom, scattering, spinor, foil_cluster


class Metal(unittest.TestCase):
    def test_constant_and_coulomb_angular_average(self):
        r = np.array([1.e-7,.1,.25,1.,2.])
        d = np.array([3.,5.,6.])
        n = np.array([2,6,4])
        s = np.linspace(.5,10.,101)
        for y,ref in [(np.ones_like(s),n.sum()),(1./s,(n/d).sum()),
                      (s**2,n@(d*d)+r*r*n.sum())]:
            np.testing.assert_allclose(metal.average(r,d,n,s,y),ref,rtol=2.e-8)
        with self.assertRaises(ValueError):
            metal.average(r,d,n,s[:-25],s[:-25])

    def test_potential_and_charge(self):
        for z in (40,41):
            a = rel_atom.solve(z)
            env = metal.cell(a)
            self.assertLess(env.interstitial,0.)
            self.assertLess(abs(env.field(env.radius)),1.e-10)
            self.assertGreater(env.mu,0.)
            self.assertLess(env.mu,2.)
            charge = env.inner+env.density*env.volume
            self.assertAlmostEqual(charge,z,places=8)
            self.assertLess(env.inner,z)
            self.assertGreater(env.inner,z-6)
            self.assertLess(abs(env.field(1.e-6)*1.e-6+z),.005)
            extra = metal.cell(a,cutoff=6)
            self.assertLess(abs(env.mu-extra.mu)*27.212,1.e-4)
            self.assertLess(abs(env.interstitial-extra.interstitial)*27.212,1.e-4)
            with self.assertRaises(ValueError):
                metal.cell(a,fraction=1.01)

    def test_shift_both_fields_preserves_scattering(self):
        x = np.array([.2,2.,8.,30.,75.])
        a = rel_atom.solve(40)
        env = metal.cell(a)
        with spinor.build_kernel() as lib:
            args = [lib,a,x,env.radius,3]
            first = foil_cluster.match(*args,field=env.field)
            second = foil_cluster.match(*args,field=lambda r:(env.field(r)+1.234)-1.234)
        for i in [1,2]:
            for k,v in first[i].items():
                np.testing.assert_allclose(v,second[i][k],rtol=2.e-10,atol=1.e-12)
