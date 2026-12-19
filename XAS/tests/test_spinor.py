import unittest
import numpy as np
from src.spinor import branches, radius_mesh, build_kernel, radial, partial, propagate, gaussian_nodes


class SpinorTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ctx=build_kernel()
        cls.lib=cls.ctx.__enter__()

    @classmethod
    def tearDownClass(cls):
        cls.ctx.__exit__(None,None,None)

    def test_channels(self):
        self.assertAlmostEqual(dict(branches(-1))[1],1/3)
        self.assertAlmostEqual(dict(branches(-1))[-2],2/3)
        for k in (-3,2,-2,1,-1):
            self.assertAlmostEqual(sum(w for _,w in branches(k)),1.)
            for v,w in branches(k):
                self.assertGreater(w,0.)
                ell=lambda p:p if p>0 else -1-p
                self.assertEqual(abs(ell(k)-ell(v)),1)
        with self.assertRaises(ValueError):
            branches(0)

    def test_hydrogen_source_into_free_dirac_states(self):
        c=137.0359895
        k=np.array([.04,.2,.8,1.,3.,6.])
        e=k*k/(np.hypot(1.,k/c)+1.)
        grid=radius_mesh(1.e-7,46.,k.max(),1.)
        r=gaussian_nodes(grid)
        zero=np.zeros_like(r)
        true=np.sqrt((2+e/c**2)/(np.pi*k))*16*k*k/(1+k*k)**3
        for kap in (1,-2):
            m=radial(self.lib,grid,zero,2*r*np.exp(-r),zero,0,kap,e,c)
            np.testing.assert_allclose(abs(m),true,rtol=5.e-5,atol=0.)

    def test_determinant(self):
        g=np.linspace(.1,8,2001)
        r=gaussian_nodes(g)
        vs=-3*np.exp(-r)/r
        z=np.zeros_like(r)
        e=np.array([.1,1.,2.])
        y=np.stack([propagate(self.lib,g,vs,z,z,-1,e,137.,a)[:,:2] for a in np.eye(2)],axis=2)
        np.testing.assert_allclose(np.linalg.det(y),1.,atol=2.e-10,rtol=0.)

    def test_against_independent_ivp_with_both_components(self):
        from scipy.integrate import solve_ivp
        g=np.geomspace(.1,9.,1501)
        r=gaussian_nodes(g)
        E,c=2.5,137.
        def f(x,y):
            p,q,_=y
            a=(E+1./x)/c
            return [p/x+(2*c+a)*q,-q/x-a*p,x*np.exp(-x)*(p+7*q)]
        ref=solve_ivp(f,(g[0],g[-1]),[1,0,0],method='DOP853',rtol=1e-12,atol=1e-14)
        val=propagate(self.lib,g,-1/r,np.exp(-r),7*np.exp(-r),-1,np.array([E]),c,[1,0])
        np.testing.assert_allclose(val[0],ref.y[:,-1],rtol=3e-6,atol=1.e-10)

    def test_invalid_energies_and_outer_boundary(self):
        g=np.linspace(.1,1.,100)
        z=gaussian_nodes(g)*0
        for e in ([-1.],[0.],[np.inf],[]):
            with self.assertRaises(ValueError):
                radial(self.lib,g,z,z,z,1.,1,e,137.)
        with self.assertRaises(ValueError):
            radial(self.lib,g,z+1.,z,z,1.,1,[.1],137.)

    def test_reject_false_zero_and_impossible_aggregate(self):
        from experiments.spinor_check import verify_raw
        from pathlib import Path
        import json
        import copy
        path=Path(__file__).parents[1]/'results'
        doc,base=[json.loads((path/(k+'.json')).read_text()) for k in ('spinor','niobium')]
        verify_raw(doc,base)
        for key,value in [('predicted_I2_mean',0.),('mean_absolute_error_counts',0.),
                          ('predicted_I2_mean',float('inf')),('mean_absolute_relative_error',float('nan'))]:
            bad=copy.deepcopy(doc)
            bad['rows']['3921']['near_edge']['ionized_all'][key]=value
            with self.assertRaises(ValueError):
                verify_raw(bad,base)

    def test_strict_threshold(self):
        from src.rel_atom import solve
        a=solve(41,intervals=1200)
        w=np.array([18950.,18970.,18985.])
        s=partial(self.lib,a,'1s1/2',w,18970.)
        np.testing.assert_array_equal(s[:2],np.zeros(2))
        self.assertGreater(s[2],0.)
        with self.assertRaises(ValueError):
            partial(self.lib,a,'1s1/2',-w,18970.)
