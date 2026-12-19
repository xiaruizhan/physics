import unittest
import numpy as np
from src.atom import solve
from src.dirac import C, point_energy, core_energy


class CoreDirac(unittest.TestCase):
    def test_unscreened_energy(self):
        for z in (1,26,41,79):
            a=solve(z,model='bare')
            self.assertLess(abs(core_energy(a)/point_energy(z)-1),2e-9)

    def test_schrodinger_limit(self):
        a=solve(26,model='lda')
        nr=core_energy(a,c=1.e5)
        self.assertLess(abs(nr/a.eps_1s-1),2e-5)
        self.assertLess(core_energy(a),nr)

    def test_match_invariance(self):
        a=solve(41,model='lda')
        self.assertAlmostEqual(core_energy(a,match=.7),core_energy(a,match=1.5),places=6)

    def test_reject_unphysical_branches(self):
        a=solve(41,model='lda')
        for c in (41.,0.,np.nan):
            with self.assertRaises(ValueError):
                core_energy(a,c=c)
        with self.assertRaises(ValueError):
            core_energy(solve(26,model='lda',maxiter=1))
