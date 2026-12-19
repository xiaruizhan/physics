"""No measured intensities. Independent comparisons with the real-harmonic route."""
import copy
import json
from pathlib import Path
import unittest

import numpy as np
from scipy.linalg import block_diag

from src import angular_shell as ang, scattering as sc, foil_cluster as fc, metal, rel_atom, spinor


class AngularShell(unittest.TestCase):
    def test_axial_translation_and_large_hankel_leakage(self):
        R = np.array([1.03, -3.12, 2.6])
        C = block_diag(*(sc._unitary(l) for l in range(5)))
        tr = ang.Translator(12)
        D = tr.rotation(R)
        for k in (.095, 1.63):
            z = tr.axis(k*np.linalg.norm(R))
            h = D @ z @ D.conj().T
            # Tiny out-of-triangle roundoff times y_24 would wreck low orders.
            actual = C.conj().T @ h[:25, :25] @ C
            truth = sc.translation(R, 4, k)
            np.testing.assert_allclose(actual, truth, rtol=1.e-11, atol=5.e-10)

    def test_two_irreps_and_all_schur_prefixes(self):
        for Z in (40, 41):
            r, g = sc.geometry(Z, 2)
            model = ang.Shells(Z, 4)
            delta = {j: .45*np.sin(1.73*j) for j in model.channels}
            t = {j: np.expm1(2j*v)/2 for j,v in delta.items()}
            d = {j: np.exp(1j*delta[j])*abs(j) for j in (1, -2)}
            result = model.solve(1.25, t, d, low=1)
            for i, strength in enumerate(result['values']):
                op = sc.Cluster(r,g,i+1)
                expected = op.strength([1.25], {j: np.array([t[j]]) for j in op.channels},
                                      {j: np.array([v]) for j,v in d.items()})
                np.testing.assert_allclose(strength, expected[0], rtol=5.e-10)
            self.assertLess(max(result['flux']), 2.e-12)
            self.assertLess(max(result['residual']), 2.e-12)
            free = model.solve(1.25, dict.fromkeys(t, 0j), d, low=1)
            np.testing.assert_allclose(free['values'], fc.single(d), rtol=1.e-13)
            with self.assertRaises(ValueError):
                model.solve(1.25, dict(t) | {1: -.05}, d)

    def test_high_channel_boundary_match_and_refinement(self):
        atom = rel_atom.solve(40, intervals=2400, tol=1.e-10)
        e = np.array([.125, 10.125, 150.125])
        with spinor.build_kernel() as lib:
            for env in (None, metal.cell(atom)):
                k,t,d = ang.match(lib, atom, e, 12, env)
                k2,t2,d2 = ang.match(lib, atom, e, 12, env, scale=.5)
                ks,ts,ds = fc.match(lib, atom, e, metal.cell(atom).radius, 6,
                                    field=env.field if env else None)
                for j in ts:
                    np.testing.assert_allclose(t[j], ts[j], rtol=3.e-8, atol=1.e-12)
                for j in ds:
                    np.testing.assert_allclose(d[j], ds[j], rtol=3.e-8, atol=1.e-14)
                np.testing.assert_allclose(k, ks)
                np.testing.assert_allclose(k, k2)
                for j in t:
                    if spinor.ell(j)>6:
                        np.testing.assert_allclose(t[j], t2[j], rtol=2.e-5, atol=1.e-13)

    def test_beyond_previous_cutoff_against_unreduced_flux(self):
        # L=7 is outside Cluster's accepted range. Directly retain all
        # 13*2*64 spin states and integrate all six outgoing sources.
        z,top,k = 40,7,2.9
        op = ang.Shells(z,top)
        theta = {j:.23*np.sin(.87*j) for j in op.channels}
        t = {j:np.expm1(2j*a)/2 for j,a in theta.items()}
        d = {j:abs(j)*np.exp(1j*theta[j]) for j in (1,-2)}
        v = op.solve(k,t,d,low=6)['values']
        full = sc.full_flux(sc.geometry(z,2)[0],top,k,t,d,order=84)
        np.testing.assert_allclose(v[1],full,rtol=1.e-9)
        self.assertGreater(abs(v[0]/full-1.),1.e-3)

    def test_nonmonotone_and_unresolved_tails(self):
        from experiments import angular_check as study
        # A misleadingly good value at 3, followed by a large excursion.
        info = study.assess([1., 1.2, 1.001, 1., 1., 1.])
        self.assertEqual(info['stable_from'], 5)
        info = study.assess([1., 1., 1., .98, 1.])
        self.assertIsNone(info['stable_from'])
        with self.assertRaises(ValueError):
            study.assess([1., 1., 0., 1., 1.])

    def test_saved_controls(self):
        from experiments import angular_check as study
        data = json.loads((Path(__file__).resolve().parents[1]/'results/angular_check.json').read_text())
        study.verify(data)
        for field in ('kR', 'offset_eV', 'stable_from', 'tail_error'):
            bad = copy.deepcopy(data)
            bad['cases']['Nb']['metal'][0][field] = -1.
            with self.assertRaises(ValueError):
                study.verify(bad)


if __name__ == '__main__':
    unittest.main()
