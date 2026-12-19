"""Public synthetic counterexamples to assigning experimental phases."""
import copy
import json
import unittest
from pathlib import Path

from src import eligibility as gate
from experiments import eligibility_check as audit


class Screening(unittest.TestCase):
    def test_stoichiometry(self):
        for a,b in [("alpha-FeOOH","FeHO2"),("Fe6O8","Fe3O4"),("NaFeSi2O6","NaFe(SiO3)2"),
                    ("Fe foil","Fe"),("FeC2O4(H2O)2","FeC2O4·2H2O"),
                    ("CaFe(2+)2Fe(3+)(Si2O7)OOH","CaFe3Si2O9H"),
                    ("Fe0.5O0.75","Fe2O3")]:
            self.assertEqual(gate.composition(a)["ratio"],gate.composition(b)["ratio"])
            self.assertIsNotNone(gate.composition(a)["ratio"])
        for value in ("Unknown","iron oxide","Fe(Ti","Fe0O","Fe1-xO","CuSO4.5H2O",""):
            self.assertIsNone(gate.composition(value)["ratio"])

    def test_composition_guards(self):
        for a,b,reason in [("FeOOH","FeO2","missing_hydrogen"),
                           ("(Mg,Fe)2Al3(Si5AlO18)","Fe","variable_sites"),
                           ("Fe2O3","FeO","wrong_ratio"),
                           ("Fe2(PO4)(SO4)OH.5H2O","FePSO","missing_hydrogen"),
                           ("CaMnSi2O6","Fe","absorber_absent")]:
            self.assertIn(reason,gate.compare(a,b,"Fe")["reasons"])
        self.assertFalse(gate.compare("FeOOH","FeHO2","Fe")["reasons"])
        self.assertIn("variable_sites",gate.compare("(Fe,Mg)O","FeMgO","Fe")["reasons"])

    def test_coverage_and_rejection(self):
        good = {"a":dict(formula="Fe",digest="x"),"b":dict(formula="Fe",digest="y")}
        def check(ids,ref,source="Fe"):
            return gate.assess(source,"Fe","Fe",ids,ref)
        self.assertEqual(check(["a","b"],good)["decision"],"screen_only")
        self.assertIsNone(check(["a","b"],good)["assignment"])
        self.assertIn("missing_spectrum",check(["a","missing"],good)["reasons"])
        self.assertIn("no_candidates",check([],good)["reasons"])
        self.assertEqual(check(["a"],good)["decision"],"abstain")
        self.assertEqual(check(["a","b"],good,"(Mg,Fe)O")["decision"],"abstain")
        changed = dict(good,b=dict(formula="FeO",digest="y"))
        self.assertIn("candidate_mismatch",check(["a","b"],changed)["reasons"])
        collision = dict(good,b=good["a"])
        self.assertIn("duplicate_spectrum",check(["a","b"],collision)["reasons"])
        with self.assertRaises(ValueError):
            check(["a","a"],good)

    def test_leakage_groups_are_transitive(self):
        rows = [("a","u","1"),("b","u","2"),("c","","2"),("d","v","3"),("e","",""),("f","","")]
        self.assertEqual(gate.groups(rows),[["a","b","c"],["d"],["e"],["f"]])
        self.assertEqual(gate.groups(rows[::-1]),gate.groups(rows))
        with self.assertRaises(ValueError):
            gate.groups(rows+[rows[0]])

    def test_public_summary_fails_closed(self):
        path = Path(__file__).resolve().parents[1]/"results/eligibility.json"
        original = json.loads(path.read_text())
        self.assertTrue(audit.verify(original))
        for mutate in (
            lambda r:r.update(eligible_for_ranking=True),
            lambda r:r["counts"].update(unique_scans=76),
            lambda r:r["scans"][0]["assessment"].update(assignment="Fe"),
            lambda r:r["scans"][1].update(uid=r["scans"][0]["uid"]),
            lambda r:r["scans"][0].update(catalog_formula="H2"),
            lambda r:r["scans"][0].update(time_series=[0.4,0.5]),
            lambda r:r["scans"][0].update(source_sha256="0"*64),
            lambda r:r["library"].pop(next(iter(r["library"]))),
        ):
            value = copy.deepcopy(original)
            mutate(value)
            with self.assertRaises((ValueError,KeyError)):
                audit.verify(value)
