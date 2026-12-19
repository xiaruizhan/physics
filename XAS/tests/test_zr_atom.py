"""Independent RLDA control before using the Zr reference foil.

NIST SRD 141, neutral Zr [Kr] 4d2 5s2
https://www.nist.gov/pml/atomic-reference-data-electronic-structure-calculations/atomic-reference-data-electronic-7-17
"""
import unittest
from src.rel_atom import solve


class ZirconiumAtomicControls(unittest.TestCase):
    def test_rlda_ground_state(self):
        a,b=[solve(40,intervals=n) for n in (2400,4800)]
        for atom in [a,b]:
            self.assertTrue(atom.converged)
            self.assertAlmostEqual(sum(atom.occupations.values()),40.)
            self.assertEqual(atom.occupations['5s1/2'],2.)
        self.assertAlmostEqual((4*b.total_energy-a.total_energy)/3,-3590.981773,delta=1e-3)
        self.assertAlmostEqual((4*b.eps_1s-a.eps_1s)/3,-651.299693,delta=1e-4)
