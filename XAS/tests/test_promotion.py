"""Constrained compensating occupations, not a metal or a spectral transition."""
import json
from pathlib import Path
import unittest
import numpy as np
from src import promotion as p, rel_atom


class PromotionTest(unittest.TestCase):
    def test_occupancy_pauli_and_invalid_requests(self):
        for z, shell, f in [(40,'5s',1.),(41,'5p',.5),(39,'4d',1.),
                            (41,'4d',1.01),(41,'4d',-.01),(41,'4d',float('nan'))]:
            with self.assertRaises(ValueError):
                p.solve(z, shell, f, intervals=1200)

    def test_charged_endpoint_and_neutrality(self):
        charged = p.solve(41,'4d',0.,intervals=1200)
        legacy = rel_atom.solve(41,core_hole=1.,intervals=1200,tol=1.e-10)
        self.assertAlmostEqual(charged.total_energy,legacy.total_energy,places=7)
        for dest in ('4d','5s'):
            a = p.solve(41,dest,1.,intervals=1200)
            self.assertTrue(a.converged)
            self.assertEqual(a.occupations['1s1/2'],1.)
            self.assertAlmostEqual(a.charges.sum(),41.,places=9)
            self.assertLess(a.total_energy,charged.total_energy)
            self.assertAlmostEqual(a.occupations['5s1/2'],2. if dest=='5s' else 1.)
            self.assertAlmostEqual(a.occupations['4d3/2'],2. if dest=='4d' else 1.6)
            self.assertAlmostEqual(a.occupations['4d5/2'],3. if dest=='4d' else 2.4)
            self.assertLess(abs(p.energy_from_spinors(a)-a.total_energy),1.e-7)

    def test_fractional_occupation_directional_derivative(self):
        for z, dest in ((40,'4d'),(41,'5s')):
            ds=.001
            lo,a,hi=[p.solve(z,dest,f,intervals=1200) for f in (.5-ds,.5,.5+ds)]
            self.assertAlmostEqual(a.charges.sum(),z-.5,places=9)
            self.assertAlmostEqual(p.slope(a,dest),(hi.total_energy-lo.total_energy)/(2*ds),places=6)
            self.assertLess(abs(a.v[-1]*a.r[-1]+.5),1.e-5)

    def test_frozen_counterfactual_does_not_change_charged_result(self):
        a = p.solve(41,'4d',0.,intervals=1200)
        charged = a.total_energy
        initial = a.occupations.copy()
        frozen = p.frozen_energy(a,'4d')
        self.assertEqual(a.occupations,initial)
        self.assertEqual(a.total_energy,charged)
        full = p.solve(41,'4d',1.,intervals=1200)
        self.assertLess(full.total_energy,frozen)
        with self.assertRaises(ValueError):
            p.frozen_energy(full,'4d')

    def test_p_channels_distinct_from_valence_compensation(self):
        # The added 5p test is an unoccupied-branch control only.
        for z in (40,41):
            a=p.p_channel(z,1.,intervals=1200)
            self.assertAlmostEqual(a.charges.sum(),z,places=9)
            for key,k,w in [('5p1/2',1,1./3),('5p3/2',-2,2./3)]:
                self.assertEqual(a.kappa[key],k)
                self.assertAlmostEqual(a.occupations[key],w)
                self.assertLess(a.eigenvalues[key],0.)
                self.assertGreater(a.eigenvalues[key],a.eigenvalues['4'+key[1:]])
                self.assertGreater(p.p_radial_squared(a)[key],0.)
            self.assertLess(abs(p.energy_from_spinors(a)-a.total_energy),1.e-7)
        with self.assertRaises(ValueError):
            p.p_radial_squared(p.solve(41,'4d',1.,intervals=1200))

    def test_incomplete_scf_must_not_be_accepted(self):
        with self.assertRaises(ArithmeticError):
            p.solve(40,'4d',1.,intervals=1200,maxiter=1)

    def test_offline_rejects_wrong_physical_claim_and_inconsistent_evidence(self):
        from experiments import promotion_check as check
        path=Path(check.__file__).resolve().parents[1]/'results/promotion.json'
        d=json.loads(path.read_text())
        self.assertTrue(check.verify(d))
        for key,value in [('metal_threshold',True),('fit_to_experiment',True),('compensation_E1_allowed',True)]:
            with self.assertRaises(ValueError):
                check.verify({**d,key:value})
        altered=json.loads(path.read_text())
        altered['p_controls']['Zr']['intensity_calculated']=True
        with self.assertRaises(ValueError):
            check.verify(altered)
        altered=json.loads(path.read_text())
        altered['p_controls']['Nb']['primary'][2]['states']['5p_1']['p1_Eh']=.002
        with self.assertRaises(ValueError):
            check.verify(altered)
        d['cases']['Nb']['extrapolated']['4d']['attachment_eV'] += 1.
        with self.assertRaises(ValueError):
            check.verify(d)


if __name__=='__main__':
    unittest.main()
