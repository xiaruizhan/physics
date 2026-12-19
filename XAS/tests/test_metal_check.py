import copy
import unittest
import numpy as np
from experiments import metal_check as mc, paths_check as paths
from src import rel_atom, metal, spinor


class TestMetalReport(unittest.TestCase):
    def test_one_site_zero_fermi_control(self):
        a = rel_atom.solve(40)
        b = metal.cell(a)
        x = np.array([1.,5.,15.,50.])
        with spinor.build_kernel() as lib:
            first = mc.strength(lib,a,x,b,occupied=False,shells=0)
            second = mc.strength(lib,a,x+b.mu*mc.fc.HARTREE_EV,b,occupied=False,shells=0)
            filled = mc.strength(lib,a,x,b,occupied=True,shells=0)
        self.assertGreater(np.linalg.norm(first/second-1.),.01)
        np.testing.assert_allclose(second,filled,rtol=1.e-12)

    def test_local_budget_if_present(self):
        if not (paths.ROOT/'results/metal.json').exists():
            self.skipTest('not measured')
        report = paths._saved('metal')
        mc.verify(report)
        for k,v in [('energy_shift_eV',10.),('admission','pass'),('verified_structure',True)]:
            with self.assertRaises(ValueError):
                mc.verify(dict(report,**{k:v}))
        for key in ['mu_eV','sphere_electrons','interstitial_electrons']:
            doc = copy.deepcopy(report)
            doc['physics']['Nb'][key] = -1.
            with self.assertRaises(ValueError):
                mc.verify(doc)
        bad = copy.deepcopy(report)
        bad['runs']['3639']['models']['metal']['whole']['mare'] = 0.
        with self.assertRaises(ValueError):
            mc.verify(bad)
