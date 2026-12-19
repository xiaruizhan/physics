"""Synthetic arrays and public summaries only. No external solver required."""
import json
import unittest

import numpy as np

from experiments import classic_run as run, classic_check as check, classic_units as units


class ClassicPF(unittest.TestCase):
    def test_crystals(self):
        # bcc: eight first neighbours. hcp alpha-Zr: split shell at finite c/a.
        for el, expected in [("Nb",[3.3004*np.sqrt(3)/2]*8),
                             ("Zr",[np.hypot(3.232/np.sqrt(3),5.1476/2)]*6+[3.232]*6)]:
            atoms = np.asarray(run.cluster(el))
            self.assertEqual(len(np.unique(atoms,axis=0)),len(atoms))
            np.testing.assert_allclose(atoms.mean(axis=0)[:2],0.,atol=1.e-13)
            np.testing.assert_allclose(np.linalg.norm(atoms[:len(expected)+1],axis=1),[0,*expected])
            self.assertTrue((np.linalg.norm(atoms,axis=1)<=10.).all())

    def test_no_shift_and_no_fms_for_high_k(self):
        for el in run.ELEMENTS:
            for case in run.CASES:
                inp = run.feff_input(el,case)
                for word in ("SETEDGE","CORRECTIONS"):
                    self.assertNotIn(word,inp)
                self.assertIn("\nABSOLUTE\n",inp)
                self.assertIn("\nEGRID\n",inp)
                if el=="Zr":
                    self.assertIn("CONTROL 1 1 0 1 1 1",inp)
                    self.assertNotIn("FMS",inp)
                else:
                    self.assertIn("FMS",inp)
            self.assertEqual(run.feff_input(el,"primary"),run.feff_input(el,"repeat"))
            self.assertNotIn("ABSOLUTE",units.normalization_deck(el))
            self.assertIn("Energpho",run.fdmnes_input(el))
            self.assertNotIn("Shift",run.fdmnes_input(el))
        with self.assertRaises(ValueError):
            run.feff_input("Zr","fit")

    def setUp(self):
        self.data = np.array([[10.,-11.,-1.,1.e-4,.7e-4,.3e-4],
                              [11.,-10.,0.,2.e-4,1.5e-4,.5e-4],
                              [12.,-9.,1.,3.e-4,3.5e-4,-.5e-4]])
        self.header = ("FEFF 10.0.0\nAbs Z=41 example K  shell\n0/ 0 paths used\n"
                       "xsedge+ 50, used to normalize mu 1.0000E+00\n"
                       "Energy zero shift, vr, vi 0.0 0.0\nomega e k mu mu0 chi")
        self.log = "Convergence reached in 12 iterations\nDone with module: XAS spectra"
        self.x = np.array([10.5,11.5])

    def parse(self):
        return check.feff(self.data,self.header,self.log,self.x,"Nb","primary")

    def test_absolute_and_atomic_K_are_alternatives(self):
        (k,mu0), attrs = self.parse()
        np.testing.assert_allclose(k,[.015,.025])
        np.testing.assert_allclose(mu0,[.011,.025])
        self.assertEqual(attrs["k_zero_eV"],11.)

    def test_zero_exit_code_is_not_an_acceptance(self):
        self.assertFalse(run.program_ok("Error: Unexpected end of record while reading from gg.bin."))
        self.assertFalse(run.program_ok("normal exit",fdm_error=True))
        self.assertTrue(run.program_ok("Done with module: XAS spectra"))

    def test_bad_grid_no_extrapolation(self):
        for bad in ([10.,10.,12.],[10.,11.,11.2],[10.,11.3,12.]):
            self.data[:,0]=bad
            with self.assertRaises(ValueError):
                self.parse()

    def test_coarse_zr_cannot_pass(self):
        self.header = self.header.replace("41","40").replace("0/ 0","4/ 7")
        with self.assertRaisesRegex(ValueError,"unresolved"):
            check.feff(self.data,self.header,self.log,self.x,"Zr","primary")

    def test_unit_energy_and_scf_guards(self):
        old = self.header
        for key,replacement in [("1.0000E+00","1.09E-04"),("0.0 0.0","9.0 0.0"),
                                ("K  shell","L3 shell"),("omega e","e omega")]:
            self.header = old.replace(key,replacement)
            with self.assertRaises(ValueError):
                self.parse()
        self.header = old
        self.log += "\nFixing edge energy from Elam table"
        with self.assertRaises(ValueError):
            self.parse()
        self.log = "Incomplete SCF"
        with self.assertRaises(ValueError):
            self.parse()

    def test_bad_cross_sections(self):
        for bad in (np.nan,-1.,.001):
            self.data[0,3]=bad
            with self.assertRaises(ValueError):
                self.parse()

    def test_allsite_and_scale(self):
        q = np.column_stack((np.linspace(19.,20.,11),np.ones(11)))
        cell = q.copy()
        cell[:,1]*=2
        self.assertEqual(units.allsite_sum(cell,q,q)["sum_relative_error"],0.)
        with self.assertRaises(ValueError):
            units.allsite_sum(q,q,q)
        scaled = self.data.copy()
        scaled[:,3:]/=.003
        self.assertLess(units.check_normalization(self.data,scaled,.003),1.e-12)
        with self.assertRaises(ValueError):
            units.check_normalization(self.data,scaled,.03)

    def test_public_artifacts_and_counterexamples(self):
        root = run.ROOT/"results"
        units_doc = json.loads((root/"classic_units.json").read_text())
        self.assertTrue(units.verify(units_doc))
        units_doc["foils"]["Zr"]["fdmnes_allsite"]["site_mismatch"]=.5
        with self.assertRaises(ValueError):
            units.verify(units_doc)
        for path,value in [(("fit_to_experiment",),True),
                           (("eligible_for_timing_ranking",),True),
                           (("electronic_runs","primary","Zr","max_step_in_window"),1.),
                           (("electronic_runs","fdmnes","Zr","multiplier"),1.),
                           (("models","fdmnes","energy_source"),"FEFF_native_omega"),
                           (("models","feff","above","mare"),0.)]:
            doc = json.loads((root/"classic_pf.json").read_text())
            self.assertTrue(check.verify(doc))
            field = doc
            for k in path[:-1]:
                field=field[k]
            field[path[-1]]=value
            with self.assertRaises(ValueError):
                check.verify(doc)
