"""Independent checks against the axial-rotation and Schur-prefix solver."""
import unittest
import numpy as np
from scipy.special import sph_harm_y

from src import projected_shell as ps, angular_shell as ang, scattering as sc
from src import metal, rel_atom, spinor, foil_cluster as fc


class ProjectedShell(unittest.TestCase):
    def test_complex_gaunt_direction_and_zeros(self):
        L = 5
        R = np.array([1.2,-1.3,1.5])
        tr = ang.Translator(L)
        D = tr.rotation(R)
        p = np.arange(2*L+1)[:,None,None]
        M = tr.m[:,None]-tr.m[None,:]
        a,b = tr.l[:,None],tr.l[None,:]
        coef = ps._gaunt(L)
        reject = ((abs(M)>p)|(p<abs(a-b))|(a+b<p)|((p+a+b)%2!=0))
        self.assertTrue((coef[reject]==0.).all())
        theta = np.arccos(R[2]/np.linalg.norm(R))
        phi = np.arctan2(R[1],R[0])
        Y = np.sqrt(4*np.pi)*sph_harm_y(p,M,theta,phi).conj()
        for k in (.45,2.15):
            x = k*np.linalg.norm(R)
            H = np.einsum('aij,aij,a->ij',Y,coef,sc._h(p[:,0,0],x))
            np.testing.assert_allclose(H,D@tr.axis(x)@D.conj().T,rtol=1.e-10,atol=1.e-8)

    def test_one_dark_dipole_sector(self):
        # A single-channel zero is compatible with a finite total cross section.
        k = np.array([1.,2.])
        for z in (40,41):
            solver = ps.Solver(z,3)
            t = {j:np.zeros(2,complex) for j in (-4,-3,-2,-1,1,2,3)}
            d = {1:np.array([3j,0.]),-2:np.array([0.,2.])}
            with np.errstate(invalid='raise',divide='raise'):
                data = solver.solve(k,t,d,[3,3])
            np.testing.assert_allclose(data['values'],[3.,8./3.],rtol=1.e-13)
            other = ang.Shells(z,3)
            for i,w in enumerate(k):
                nested = other.solve(w,{j:v[i] for j,v in t.items()},{j:v[i] for j,v in d.items()})
                self.assertAlmostEqual(nested['values'][0],data['values'][i])
                self.assertLess(nested['residual'][0],1.e-13)
            self.assertTrue(np.isfinite(data['residual']).all())
            self.assertLess(max(data['residual']),1.e-13)
            with self.assertRaises(ValueError):
                solver.solve(k,t,{1:d[1],-2:np.zeros(2)},[3,3])

    def test_scrambled_cutoffs_both_lattices(self):
        for z in (40,41):
            L = 5
            k = np.array([1.9,1.1,1.5,1.9,1.85])
            cut = np.array([5,3,4,3,5])
            ref = ang.Shells(z,L)
            phases = {j:.3*np.sin(1.45*j*k) for j in ref.channels}
            t = {j:.5*np.expm1(2j*a) for j,a in phases.items()}
            d = {j:np.exp(1j*phases[j])*abs(j) for j in (1,-2)}
            op = ps.Solver(z,L)
            expected = []
            for i,w in enumerate(k):
                y = ref.solve(w,{j:a[i] for j,a in t.items()},{j:a[i] for j,a in d.items()})
                expected.append(y['values'][cut[i]-3])
            got = op.solve(k,t,d,cut)
            np.testing.assert_allclose(got['values'],expected,rtol=5.e-11,atol=0.)
            self.assertLess(max(got['residual']),1.e-11)
            self.assertLess(max(got['flux']),1.e-11)
            free = op.solve(k,{j:np.zeros_like(k) for j in t},d,cut)
            np.testing.assert_allclose(free['values'],fc.single(d),rtol=2.e-13)
            for bad in (cut+5,cut[:-1],cut+.1):
                with self.assertRaises(ValueError):
                    op.solve(k,t,d,bad)
            with self.assertRaises(ValueError):
                op.solve(k,t | {1:.1j*np.ones_like(k)},d,cut)
            with self.assertRaises(ValueError):
                op.solve(k,t,{1:d[1]},cut)

    def test_physical_metal_and_extra_radial_channels(self):
        # No scans. The highest radial order supplied may exceed the largest
        # selected cutoff. Match the original angular solver at each cutoff.
        atom = rel_atom.solve(40,intervals=2400,tol=1.e-10)
        env = metal.cell(atom)
        e = np.array([.125,20.125,40.125,65.125])+env.mu*fc.HARTREE_EV
        with spinor.build_kernel() as lib:
            k,t,d = ang.match(lib,atom,e,12,env)
        cut = np.maximum(3,np.ceil(k*env.radius).astype(int)+1)
        ref = ang.Shells(40,int(max(cut)))
        expected = []
        for i,w in enumerate(k):
            y = ref.solve(w,{j:t[j][i] for j in ref.channels},{j:a[i] for j,a in d.items()})
            expected.append(y['values'][cut[i]-3])
        got = ps.Solver(40,int(max(cut))).solve(k,t,d,cut)
        np.testing.assert_allclose(got['values'],expected,rtol=1.e-10,atol=0.)


if __name__=='__main__':
    unittest.main()
