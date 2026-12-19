"""Unequal-center oracle in real harmonics, all sites and all six incoming sources."""
import unittest
from unittest.mock import patch

import numpy as np

from src import central_site as cs, scattering as sc, projected_shell as ps
from src import angular_shell as ang, metal, rel_atom, spinor, foil_cluster as fc


def _dense(z,L,k,host,center,d):
    """No site or spin reduction, no embedding and no local optical identity."""
    r,_ = sc.geometry(z,2)
    n = (L+1)**2
    def local(t):
        T = np.zeros((2*n,2*n),complex)
        for l in range(L+1):
            cut = slice(2*l*l,2*(l+1)**2)
            P = sc.jplus(l)
            T[cut,cut] = t[-l-1]*P+t.get(l,0.)*(np.eye(len(P))-P)
        return T

    tc,th = local(center),local(host)
    A = np.eye(len(r)*2*n,dtype=complex)
    for i,ri in enumerate(r):
        for j,rj in enumerate(r):
            if i!=j:
                H = np.kron(sc.translation(ri-rj,L,k),np.eye(2))
                A[i*2*n:(i+1)*2*n,j*2*n:(j+1)*2*n] = -(tc if i==0 else th)@H
    S = np.zeros((len(A),6),complex)
    P = sc.jplus(1)
    S[2:8] = d[-2]*P+d[1]*(np.eye(6)-P)
    X = np.linalg.solve(A,S).reshape(len(r)*n,12)
    u,w = sc.sphere(80)
    field = sc.harmonics(u,L)*(-1j)**sc.degrees(L)
    propagator = np.exp(-1j*k*(u@r.T))[:,:,None]*field[:,None,:]
    far = propagator.reshape(len(w),-1)@X
    return w@(abs(far)**2).sum(axis=1)/6.


def _channels(k,L,sign):
    phase = {j:sign*.45*np.sin(.79*j*k) for j in range(-L-1,L+1) if j}
    return ({j:.5*np.expm1(2j*a) for j,a in phase.items()},
            {j:np.exp(1j*phase[j])*(1.+.15*j) for j in (1,-2)})


class CentralSite(unittest.TestCase):
    def test_reuse_and_only_one_excited_site(self):
        k = np.array([1.203,1.745,1.378])
        levels = np.array([3,4,3])
        h,dh = _channels(k,4,1.)
        t,d = _channels(k,4,-1.6)
        cases = {'neutral':(h,dh),'hole':(t,d),'phase_only':(t,dh),
                 'scaled':(t,{j:1.5*x for j,x in d.items()})}
        for z in (40,41):
            model = cs.Solver(z,4)
            with patch.object(cs,'zgetrf',wraps=cs.zgetrf) as count:
                result = model.solve(k,h,cases,levels)
                self.assertEqual(count.call_count,2*len(k))
            same = ps.Solver(z,4).solve(k,h,dh,levels)
            all_changed = ps.Solver(z,4).solve(k,t,d,levels)['values']
            np.testing.assert_allclose(result['neutral']['values'],same['values'],rtol=1.e-11)
            self.assertGreater(max(abs(result['hole']['values']/all_changed-1.)),.05)
            # Equal input weights over all six states make a right-unitary
            # change of the source phases invisible in the unpolarized trace.
            np.testing.assert_allclose(result['hole']['values'],result['phase_only']['values'],
                                       rtol=1.e-12)
            np.testing.assert_allclose(result['scaled']['values'],2.25*result['hole']['values'],
                                       rtol=1.e-12)
            for name in cases:
                self.assertLess(max(result[name]['residual']),1.e-12)
                self.assertLess(max(result[name]['flux']),1.e-12)
            for i in (0,1):
                def one(table):
                    return {j:v[i] for j,v in table.items()}
                exact = _dense(z,int(levels[i]),k[i],one(h),one(t),one(d))
                np.testing.assert_allclose(result['hole']['values'][i],exact,rtol=1.e-10,atol=0.)

    def test_zero_host_and_dark_channel(self):
        k = np.array([1.13,1.32])
        t,d = _channels(k,3,-.9)
        d[-2] *= 0.
        h = {j:np.zeros_like(k) for j in t}
        out = cs.Solver(40,3).solve(k,h,{'dark':(t,d)},[3,3])['dark']
        np.testing.assert_allclose(out['values'],fc.single(d),rtol=1.e-13)
        self.assertLess(max(out['residual']),1.e-13)

    def test_reject_bad_channels_and_misregistration(self):
        k = np.array([1.3,1.45])
        h,dh = _channels(k,3,.8)
        m = cs.Solver(41,3)
        bad = h|{1:np.full(2,.3j)}
        for host,cases in ((bad,{'a':(h,dh)}),(h,{'a':(bad,dh)}),
                           (h,{'a':(h,{1:dh[1]})}),(h,{'a':(h,dict.fromkeys(dh,[0,0]))}),
                           (h,{}),(h,{'a':(h|{1:h[1][:1]},dh)})):
            with self.assertRaises(ValueError):
                m.solve(k,host,cases,[3,3])
        for bad_cut in ([3,4],[2,3],[3],[3.,3.]):
            with self.assertRaises(ValueError):
                m.solve(k,h,{'a':(h,dh)},bad_cut)

    def test_metal_radial_phase_and_fixed_host(self):
        z = 40
        atom = rel_atom.solve(z,intervals=2400,tol=1.e-10)
        env = metal.cell(atom)
        ref = metal.cell(atom,overlap=False)
        energies = env.mu*fc.HARTREE_EV+np.array([.125,20.125,65.125])
        with spinor.build_kernel() as lib:
            k,t,d = ang.match(lib,atom,energies,12,env)
            k2,t2,d2 = ang.match(lib,atom,energies,12,ref)
        np.testing.assert_array_equal(k,k2)
        levels = np.maximum(3,np.ceil(k*env.radius).astype(int)+1)
        top = int(max(levels))
        result = cs.Solver(z,top).solve(k,t,{'host':(t,d),'local':(t2,d2)},levels)
        old = ps.Solver(z,top).solve(k,t,d,levels)
        np.testing.assert_allclose(result['host']['values'],old['values'],rtol=1.e-11,atol=0.)
        self.assertGreater(max(abs(result['local']['values']/old['values']-1.)),1.e-4)


if __name__=='__main__':
    unittest.main()
