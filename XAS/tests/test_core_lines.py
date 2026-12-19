"""Same-charge emission. Attack wrong shells, common shifts and mixed references."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from src import rel_atom, promotion


class CoreLineTest(unittest.TestCase):
    def test_one_hole_only(self):
        from src import core_lines as lines
        ref = rel_atom.solve(29, intervals=1200)
        for name, key in [('K','1s1/2'), ('L2','2p1/2'), ('L3','2p3/2')]:
            a = lines.solve(29, name, intervals=1200)
            self.assertEqual(a.core_hole, float(name == 'K'))
            occ = ref.occupations.copy()
            occ[key] -= 1
            self.assertEqual(a.occupations, occ)
            self.assertAlmostEqual(a.charges.sum(), 28., places=9)
            self.assertAlmostEqual(promotion.energy_from_spinors(a), a.total_energy, places=7)
            if name == 'K':
                old = rel_atom.solve(29, intervals=1200, core_hole=1., tol=1.e-10)
                self.assertAlmostEqual(a.total_energy, old.total_energy, places=8)

    def test_fixed_charge_derivative(self):
        from src import core_lines as lines
        dt = .001
        lo, mid, hi = (lines.solve(41, 'L3', fraction=t, intervals=1200)
                       for t in (.5-dt, .5, .5+dt))
        self.assertEqual(mid.core_hole, .5)
        self.assertEqual(mid.occupations['1s1/2'], 1.5)
        self.assertEqual(mid.occupations['2p3/2'], 3.5)
        self.assertAlmostEqual((hi.total_energy-lo.total_energy)/(2*dt),
                               mid.eps_1s-mid.eigenvalues['2p3/2'], places=5)

    def test_reject_unphysical_or_unconverged(self):
        from src import core_lines as lines
        for z, key, f in [(41,'L1',1.), (8,'L2',1.), (41,'K',.3), (40,'L3',-1.),
                          (29,'L2',float('nan')), (29,'L3',True), (22,'L2',1.1)]:
            with self.assertRaises(ValueError):
                lines.solve(z, key, fraction=f)
        with self.assertRaises(ArithmeticError):
            lines.solve(29, 'L2', intervals=1200, maxiter=1)


class PublicEvidenceTest(unittest.TestCase):
    def setUp(self):
        from experiments import core_lines_check as check
        self.check = check
        self.report = json.loads((Path(check.__file__).resolve().parents[1]
                                  / 'results/core_lines.json').read_text())

    def test_public_report_and_residuals(self):
        d = self.report
        self.assertTrue(self.check.verify(d))
        self.assertEqual(set(d['cases']), {'Ti','Fe','Cu','Zr','Nb','Pd'})
        self.assertEqual(d['cases']['Cu']['reference']['vapor']['K'], '8987.89(50)')
        self.assertEqual(d['cases']['Cu']['reference']['direct']['KL3'], '8047.8227(26)')
        for name, case in d['cases'].items():
            v = case['extrapolated_eV']
            self.assertGreater(v['KL3'], v['KL2'])
            self.assertAlmostEqual(v['split'], v['KL3']-v['KL2'], places=7)
            self.assertAlmostEqual(v['KL3'], v['K']-v['L3'], places=7)
            self.assertEqual('vapor' in case['residual_eV'], name == 'Cu')

    def test_dimensionless_flags_cannot_replace_electron_counts(self):
        d = self.report
        d['cases']['Cu']['grid'][0]['states']['K']['core_hole'] = True
        with self.assertRaises(ValueError):
            self.check.verify(d)

    def test_coherent_false_totals_require_replay(self):
        # A fully rewritten record can preserve every reported difference.
        grids = {s:c['grid'] for s,c in self.report['cases'].items()}
        first = next(iter(grids))
        for row in grids[first]:
            all_states = list(row['states'].values())
            for path in row['paths'].values():
                all_states.extend(path)
            for a in all_states:
                a['total_Eh'] += .125
                a['spinor_Eh'] += .125
                a['terms_Eh']['kinetic'] += .125
        forged = self.check._build(grids)
        self.assertTrue(self.check.verify(forged))
        with self.assertRaisesRegex(ValueError, 'SCF replay'):
            self.check.verify(forged, recompute=True)

    def test_gauge_change_leaves_only_same_charge_lines_invariant(self):
        states = deepcopy(self.report['cases']['Zr']['grid'][1]['states'])
        ref = self.check._differences(states)
        for a in states.values():
            a['total_Eh'] += .25*a['electrons']
        changed = self.check._differences(states)
        for key in ('KL2','KL3','split'):
            self.assertAlmostEqual(changed[key], ref[key], places=8)
        for key in ('K','L2','L3'):
            self.assertAlmostEqual(changed[key]-ref[key], -.25*self.check.EV, places=8)

    def test_tampering_and_cross_column(self):
        for attack in range(11):
            d = deepcopy(self.report)
            case = d['cases']['Nb']
            states = case['grid'][1]['states']
            if attack == 0:
                d['eligible_for_material_ranking'] = True
            elif attack == 1:
                states['L2'], states['L3'] = states['L3'], states['L2']
            elif attack == 2:
                states['L3']['core_hole'] = 1.
            elif attack == 3:
                case['extrapolated_eV']['KL2'] += 2.
                case['extrapolated_eV']['KL3'] += 2.   # preserves the splitting
            elif attack == 4:
                case['reference']['direct']['K'] = case['reference']['theory']['K']
            elif attack == 5:
                case['residual_eV']['theory']['KL2'] = 0.
            elif attack == 6:
                states['L3']['occupations']['4d3/2'] += 1.
                states['L3']['occupations']['4d5/2'] -= 1.
            elif attack == 7:
                states['K']['terms_Eh']['kinetic'] += 1.
            elif attack == 8:
                case['grid'][1]['paths']['L2'][0]['eps_Eh']['1s1/2'] += .5
            elif attack == 9:
                states['K']['raw_residual_Eh'] = float('nan')
            else:
                case['grid'].pop(0)
            with self.subTest(attack=attack), self.assertRaises(ValueError):
                self.check.verify(d)


if __name__ == '__main__':
    unittest.main()
