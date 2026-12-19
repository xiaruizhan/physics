import unittest
import numpy as np
from scipy.special import spherical_jn, spherical_yn
from src import scattering as sc


class Scattering(unittest.TestCase):
    def test_lattice_and_distinct_layers(self):
        for z, n, sizes in [(41, 48, [1,8,6,12]), (40, 12, [1,6,6,6])]:
            r, g = sc.geometry(z, 3)
            self.assertEqual(len(g), n)
            self.assertEqual(np.unique(np.round(np.linalg.norm(r, axis=1), 7),
                                       return_counts=True)[1].tolist(), sizes)
            for a in g:
                self.assertLess(np.min(np.linalg.norm((r @ a.T)[:,None]-r, axis=2),axis=1).max(),1.e-10)
        with self.assertRaises(ValueError):
            sc.geometry(37, 2)

    def test_hankel_translation_against_function(self):
        # Emit a wave at y. Compare its value at R+u to a local expansion
        # about R, independently for all source multipoles through d.
        R = np.array([2.,-1.1,.3])
        u = np.array([.0003,-.001,.0002])
        k = 1.5
        lm = sc.degrees(3)
        x = k*np.linalg.norm(R+u)
        target = sc.harmonics(R+u,3)*(spherical_jn(lm,x)+1j*spherical_yn(lm,x))
        local = sc.harmonics(u,3)*spherical_jn(lm,k*np.linalg.norm(u))
        np.testing.assert_allclose((local @ sc.translation(R,3,k))[:9],target[:9],atol=2.e-11,rtol=0)

    def test_pauli_projectors(self):
        for l in range(5):
            pj = sc.jplus(l)
            np.testing.assert_allclose(pj@pj,pj,atol=1.e-13)
            np.testing.assert_allclose(pj,pj.conj().T,atol=1.e-13)
            self.assertAlmostEqual(np.trace(pj).real, 2*l+2)

    def test_free_and_no_neighbors(self):
        r, g = sc.geometry(41,0)
        op = sc.Cluster(r,g,3)
        t = {j: np.array([0j]) for j in op.channels}
        d = {1:np.array([.7]),-2:np.array([2.])}
        np.testing.assert_allclose(op.strength([2.],t,d),[(.49+8.)/3],atol=1.e-13)
        r,g = sc.geometry(40,2)
        t = {j: np.array([0j]) for j in sc.Cluster(r,g,2).channels}
        np.testing.assert_allclose(sc.Cluster(r,g,2).strength([.99],t,d),[(.49+8.)/3])

    def test_direct_spin_flux_and_symmetry(self):
        for z in [40,41]:
            r,g = sc.geometry(z,2)
            op = sc.Cluster(r,g,2)
            k = np.array([.37,1.13])
            theta = {j: j*k*.19 for j in op.channels}
            t = {j: .5*(np.exp(2j*angle)-1) for j,angle in theta.items()}
            d = {j: np.exp(1j*theta[j])*abs(j) for j in (1,-2)}
            pred = op.strength(k,t,d)
            self.assertLess(op.size,12*len(r)*9)
            for i, p in enumerate(k):
                direct = sc.full_flux(r,2,p,{j:v[i] for j,v in t.items()},{j:v[i] for j,v in d.items()})
                self.assertAlmostEqual(pred[i],direct,places=9)
            # Rigid rotation and permutation of non-central sites, orbitals unchanged.
            u,_,v = np.linalg.svd(np.array([[1.,6.,3.],[2.,4.,.3],[.2,-.2,2.]]))
            Q = u@v
            r2 = np.r_[r[:1],r[:0:-1]] @ Q.T
            pred2 = sc.Cluster(r2,Q@g@Q.T,2).strength(k,t,d)
            np.testing.assert_allclose(pred,pred2,atol=1.e-9)

    def test_lossy_or_overlapping_rejected(self):
        r,g = sc.geometry(40,2)
        with self.assertRaises(ValueError):
            sc.Cluster(np.vstack([r,r[-1]]),g,2)
        with self.assertRaises(ValueError):
            sc.Cluster(r,sc.geometry(41,0)[1],2)
        op = sc.Cluster(r,g,1)
        t = {j:np.array([.1j]) for j in op.channels}
        with self.assertRaises(ValueError):
            op.strength([1.],t,{1:np.ones(1),-2:np.ones(1)})


if __name__ == '__main__':
    unittest.main()
