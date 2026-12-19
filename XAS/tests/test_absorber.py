import unittest
from dataclasses import replace
import numpy as np
from src import absorber as ab, rel_atom, metal, spinor, angular_shell as ang


class Absorber(unittest.TestCase):
    def test_constant_sphere(self):
        r = np.linspace(1.e-8,3.,501)
        phi = ab.dirichlet(r,3*r*r,2.)
        x = np.array([1.e-5,.1,.6,1.,1.999,2.])
        np.testing.assert_allclose(phi(x),.5*(4.-x*x),atol=1.e-9)
        np.testing.assert_allclose(phi.dq(x),x**3,atol=1.e-9)
        self.assertRaises(ValueError,phi,[.2,2.1])
        self.assertRaises(ValueError,ab.dirichlet,r,-r,3.5)
        outside = r**3
        outside[r>2.2] = 12.
        other = ab.dirichlet(r,outside,2.)
        np.testing.assert_allclose(other(x), (8-x**3)/12.,atol=1.e-9)

    def test_fixed_hole_and_same_site_identity(self):
        for z in (40,41):
            a = rel_atom.solve(z,tol=1.e-10)
            host = metal.cell(a)
            u = np.geomspace(1.e-7,host.radius,44)
            check = ab.central(a,a,host)
            np.testing.assert_allclose(check.field(u),host.field(u),atol=1.e-11)
            for branch in ab.HOLES:
                c = ab.charge(a,branch)
                missing = .5 if branch=='half' else 1.
                self.assertEqual(c.core_hole,missing)
                self.assertAlmostEqual(c.occupations['1s1/2'],2.-missing)
                self.assertAlmostEqual(c.charges.sum(),z-(branch=='ion'),places=7)
                sol = ab.central(a,c,host)
                self.assertEqual(sol.radius,host.radius)
                self.assertTrue(np.isfinite(sol.field(u)).all())
                self.assertLess(abs(sol.electrostatic(host.radius)),1.e-10)
                self.assertLess(sol.electrostatic(.01),-.5)
                # Relaxation can pull additional valence charge into the sphere.
                # Independently count both spinor measures without the Poisson kernel.
                different = (c.charges-a.charges)/a.weights
                mask = a.r<host.radius
                ends = np.r_[a.r[mask],host.radius]
                vals = np.r_[different[mask],np.interp(host.radius,a.r,different)]
                self.assertLess(abs(sol.charge_change-np.trapezoid(vals,ends)),3.e-5)
                self.assertGreater(abs(sol.charge_change),1.e-4)
            self.assertRaises(ValueError,ab.central,a,replace(c,Z=12),host)
            self.assertRaises(ValueError,ab.central,a,replace(c,converged=False),host)
            self.assertRaises(ValueError,ab.central,a,replace(c,charges=c.charges*2),host)
            self.assertRaises(ValueError,ab.charge,a,'invalid')

    def test_initial_spinor_is_unchanged(self):
        with spinor.build_kernel() as lib:
            a = rel_atom.solve(41,tol=1.e-10)
            p = metal.cell(a)
            center = ab.central(a,ab.charge(a,'d'),p)
            x = np.array([12.,20.,100.])
            k,t,d = ang.match(lib,a,x,5,center)
            kh,th,dh = ang.match(lib,a,x,5,p)
            np.testing.assert_array_equal(k,kh)
            self.assertGreater(max(abs(t[1]-th[1])),1.e-3)
            self.assertGreater(max(abs(d[1]/dh[1]-1.)),1.e-3)
            for v in t.values():
                np.testing.assert_allclose(abs(1+2*v),1.,atol=1.e-12)
