"""Synthetic controls for the independent PXRD comparison."""
import copy
import json
from pathlib import Path
import unittest

import numpy as np

from src.powder import q_of, reflections, rings, match, measured
from experiments import powder_check as check


class PowderTests(unittest.TestCase):
    def test_cubic_extinctions_are_species_specific(self):
        # a = 2 Å, lambda = 1 Å, window includes 100 and 110 only.
        def simulate(names):
            return reflections(2*np.eye(3), [[0]*3,[.5]*3], names, 1., (1.,42.))
        bcc = simulate(['X','X'])
        hetero = simulate(['X','Y'])
        self.assertEqual(bcc['extinct'], 3)  # 100, 010, 001 after Friedel folding
        self.assertEqual(hetero['extinct'], 0)
        np.testing.assert_allclose(q_of(bcc['angles'], 1.), [np.sqrt(.5)])
        np.testing.assert_allclose(q_of(hetero['angles'], 1.), [.5,np.sqrt(.5)])

    def test_oblique_cell_and_repeated_basis(self):
        # Reciprocal vector (1,-1/2,0) for Miller 100.
        a = np.array([[1.,0.,0.],[.5,1.,0.],[0.,0.,.6]])
        one = reflections(a, [[0]*3], ['X'], 1., (1.,75.))
        two = reflections(np.diag([2.,1.,1.]) @ a, [[.5,0.,0.],[0]*3], ['X','X'], 1., (1.,75.))
        np.testing.assert_allclose(q_of(one['angles'],1.), [1., np.sqrt(1.25)])
        np.testing.assert_allclose(one['angles'], two['angles'], atol=1.e-10)

    def test_screw_axis_and_glide_reflections(self):
        # A 2_1 screw parallel to c extinguishes 00l with odd l.
        # In this angular window the two candidate reflections are 001, 002.
        a = np.diag([1.,1.,4.])
        motif = [[.1,.2,.15],[-.1,-.2,.65]]
        screw = reflections(a,motif,['X','X'],1.,(2.,35.))
        self.assertEqual((screw['friedel_pairs'],screw['extinct']), (2,1))
        np.testing.assert_allclose(q_of(screw['angles'],1.), [.5])
        # An a glide normal to b prohibits h0l for odd h. A near miss
        # must survive, since we never enforce idealized space-group labels.
        a = np.diag([4.,1.,1.])
        for shift,expected in [(0.,[.5]),(.001,[.25,.5])]:
            motif = [[.1,.2,.15],[.6+shift,-.2,.15]]
            glide = reflections(a,motif,['X','X'],1.,(2.,35.))
            np.testing.assert_allclose(q_of(glide['angles'],1.), expected)

    def test_origin_and_permutation(self):
        a = np.diag([2.,3.,4.])
        x = np.array([[0,0,0],[.5,.5,0.],[.2,.1,.5],[.7,.6,.5]])
        base = reflections(a,x,['X','X','Y','Y'],1.,(2.,75.))
        alt = reflections(a,(x[::-1]+.572)%1.,['Y','Y','X','X'],1.,(2.,75.))
        self.assertEqual(base['extinct'], alt['extinct'])
        np.testing.assert_allclose(base['angles'],alt['angles'])
        np.testing.assert_allclose(rings([10.03,10.,10.015]),[10.0075,10.03])

    def test_matching_has_unit_capacity_and_accounts_for_extra_lines(self):
        self.assertEqual(match([1.,1.02], [.987,1.007], .015)['matched'], 2)
        near = match([1.,1.01], [1.003], .015)
        self.assertEqual(near['matched'], 1)
        self.assertAlmostEqual(near['mean_abs_relative_q'], .003)
        self.assertAlmostEqual(near['f1'], 2/3)
        full = match([1.,2.], [1.,2.], .015)
        extra = match([1.,2.], [1.,1.01,1.5,2.], .015)
        self.assertLess(extra['f1'],full['f1'])
        self.assertIsNone(match([1.], [], .015)['mean_abs_relative_q'])

    def test_bad_geometry_or_nonmonotone_peaks(self):
        for a in (np.zeros((3,3)),np.eye(3)*np.nan):
            with self.assertRaises(ValueError):
                reflections(a, [[0]*3], ['X'], 1., (1.,42.))
        for obs,calc in (([1.,1.],[1.]), ([1.],[np.nan]), ([0.],[1.]), ([2.,1.], [1.])):
            with self.assertRaises(ValueError):
                match(obs,calc,.015)
        for wl in [0.,-1.,np.nan]:
            with self.assertRaises(ValueError):
                q_of([10.],wl)

    def test_measured_only_and_data_integrity(self):
        header = ('# Column.1: 2θ\n# Column.2: Intensity\n'
                  '# Beamline.wavelength: 0.68920\n')
        rows = '2\t14\t#VALUE!\t1\n2.01\t20\t0\tNaN\n2.03\t15\t18\t-1\n0\t0\t\t\n'
        ang,val,pad = measured(header+rows, .68920)
        np.testing.assert_allclose(ang,[2.,2.01,2.03])
        np.testing.assert_allclose(val,[14.,20.,15.])
        self.assertEqual(pad,1)
        for bad in [rows.replace('2.01\t20','0\t0'), rows.replace('2.03','2.01'),
                    rows.replace('2.01','NaN')]:
            with self.assertRaises(ValueError):
                measured(header+bad,.68920)
        with self.assertRaises(ValueError):
            measured(header+rows,.7)
        with self.assertRaisesRegex(ValueError,'fingerprint'):
            check.run(Path('.'),Path(__file__))

    def test_archived_consistency_and_failures(self):
        p = Path(__file__).resolve().parents[1]/'results'/'powder.json'
        doc = json.loads(p.read_text())
        check.verify(doc)
        for field in ['sample_identity_verified','uses_xas','refinement']:
            with self.assertRaises(ValueError):
                check.verify({**doc,field:True})
        for field in ['matched','f1']:
            bad = copy.deepcopy(doc)
            next(iter(bad['candidates'].values()))['primary'][field] = 999
            with self.assertRaises(ValueError):
                check.verify(bad)
        with self.assertRaises(ValueError):
            check.verify({**doc,'candidates':{}})
        with self.assertRaises(ValueError):
            check.verify({**doc,'assignment':'Rutile'})
        for forbidden in ('/Users/', '.cache/', '"xyz"', '"abc"', '"intensity"', '"angles"'):
            self.assertNotIn(forbidden,p.read_text())
