"""Checks against independently computed observations and deliberately invalid evidence."""
from copy import deepcopy
from pathlib import Path
import json
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'tools'))
from build import BASE, compile_data
from science import admission, features, gate, validate_proposal, verify_graph


class Science(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = compile_data()
        cls.systems = cls.data['reference']['systems']
        cls.models = {r['id']:r for r in cls.data['models']}
        cls.pins = {k:r['sha256'] for k,r in cls.models.items()}

    def test_diagnostic_features(self):
        f = features([1]*121)
        self.assertEqual(f.pop('centroid_eV'),25)
        for v in f.values():
            self.assertAlmostEqual(v,1/3)
        for y in ([0]*121, [1]*120, [float('nan')]*121):
            with self.assertRaises(ValueError):
                features(y)

    def test_comparison_across_scans(self):
        v,b = [self.models[key]['experiment'] for key in ('M07','M05')]
        self.assertEqual(sum(len(x['scans']) for x in v.values()),6)
        for s in self.systems:
            for obs,base in zip(v[s]['scans'],b[s]['scans']):
                self.assertEqual(obs['id'],base['id'])
                self.assertLess(obs['mae'],base['mae'])
            self.assertAlmostEqual(v[s]['errors']['mae'],self.models['M07']['stats'][s]['error'])
        self.assertAlmostEqual(v['FeO']['spread'],.03355779843)
        self.assertAlmostEqual(v['Pd']['spread'],.01167243539)
        self.assertEqual(sum(p['sameFacility'] for p in v['FeO']['comparisons']),1)
        self.assertAlmostEqual(v['Pd']['errors']['centroid_eV'],5.74031549)
        self.assertAlmostEqual(b['Pd']['errors']['centroid_eV'],5.58830316)
        self.assertLess(v['FeO']['errors']['centroid_eV'],b['FeO']['errors']['centroid_eV'])

    def test_no_development_record_accepted(self):
        for v in self.models.values():
            self.assertFalse(v['admission']['admitted'] or v['admission']['production'])
            self.assertIn('missingIndependentBounds',v['validation']['reasons'])
            self.assertIn('noPredeclaredLimits',v['validation']['reasons'])
            self.assertIn('intermediateNumericsCleared',v['validation']['reasons'])

    def test_independent_bound_required_for_every_group(self):
        # Synthetic limits only, unrelated to the development experiment.
        p = deepcopy(self.data['policy'])
        p['limits'] = {s:{m:1 for m in p['required']} for s in self.systems}
        U = deepcopy(p['limits'])
        p['independentTruth'] = dict.fromkeys(p['independentTruth'],True)
        self.assertFalse(gate(p,self.systems,U)['accepted'])
        p['release'] = 'independent'
        self.assertTrue(gate(p,self.systems,U)['accepted'])
        for bad in (None,-1,float('nan'),1.001,True):
            U['Pd']['edge_eV'] = bad
            self.assertIn('Pd/edge_eV',gate(p,self.systems,U)['reasons'])
        del U['Pd']
        self.assertFalse(gate(p,self.systems,U)['accepted'])
        del p['independentTruth']['independentReproduction']
        self.assertFalse(gate(p,self.systems,p['limits'])['accepted'])

    def test_substance_and_non_regression(self):
        ok = {'accepted':True}
        e = dict(closedLoop=True,independentReviewer=True,reproducible=True,
                 testsComplete=True,ablation=True,strictGain=True)
        self.assertIn('noSubstantiveContribution',admission(ok,e)['missing'])
        for kind in ('newArchitecture','newPhysics','meaningfulAccuracyGain'):
            self.assertTrue(admission(ok,{**e,kind:True})['admitted'])
        e.update(newPhysics=True,allScalesNonSlower=True,noCriticalRegression=True,
                 memoryWithinBudget=True,failureRateWithinBudget=True)
        self.assertTrue(admission(ok,e)['production'])
        for key in e:
            self.assertFalse(admission(ok,{**e,key:False})['production'])
        self.assertFalse(admission({'accepted':False},e)['admitted'])

    def test_four_measured_variants(self):
        self.assertEqual(set(self.data['groups']),{'M05','M06','M08'})
        g = self.data['groups']['M08']
        self.assertEqual(g['ids'],['M05','M06','M07','M08'])
        self.assertAlmostEqual(g['effects']['all']['seconds'],.54136200179)
        for case in ('cycle','common','conflict','missing','mixed'):
            graph,models = deepcopy(self.data['lineage']),deepcopy(self.models)
            if case=='cycle':graph['M01']['parents']=['M08']
            if case=='common':graph['M08']['base']='M04'
            if case=='conflict':models['M08']['components']['hole']='none'
            if case=='missing':del graph['M06']
            if case=='mixed':models['M07']['machine']='other'
            with self.assertRaises(ValueError,msg=case):
                verify_graph(graph,models,self.data['policy']['version'])

    def test_proposal(self):
        example = (BASE/'proposals/README.md').read_text(encoding='utf-8').split('```json')[1].split('```')[0]
        obj = json.loads(example)
        def check(o):
            validate_proposal(o,self.data['tasks'],self.pins,self.data['policy'],self.models)
        check(obj)
        check(dict(obj,parents=[],type='architecture',contribution='physics'))
        for case in ('unknown','empty','wrong','stage','tamper','duplicate','incremental','approved','partial','task'):
            o = deepcopy(obj)
            if case=='unknown':o['tags']['systems']=['Cu']
            if case=='empty':o['tags']['algorithm']=' '
            if case=='wrong':o['tags']['observable']='energy'
            if case=='stage':o['target']='invalid'
            if case=='tamper':o['parents'][0]['sha256']='0'*64
            if case=='duplicate':o['parents']*=2
            if case=='incremental':o.update(type='architecture')
            if case=='approved':o.update(approved=True)
            if case=='partial':o.update(type='result');o['tags']['systems']=['Pd']
            if case=='task':o['task']='unknown'
            with self.assertRaises(ValueError,msg=case):
                check(o)
