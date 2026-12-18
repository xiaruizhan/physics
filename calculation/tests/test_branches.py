"""Trusted replay only. CI does not import, build or launch any submitted binary."""
from copy import deepcopy
import json
import math
from pathlib import Path
from statistics import mean, median
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'tools'))

import branches as b
from branch_runner import authorize, dispatch, write


class BranchPlans(unittest.TestCase):
    def setUp(self):
        self.request = b.read(b.STORE/'examples/hole-solver.json')

    def test_scan_scope_and_compatibility(self):
        req = dict(self.request,systems=['Pd'],scans=['i6gr8e'],repeats=1)
        p = b.plan(req)
        self.assertEqual(p['systems'],{'Pd':['i6gr8e']})
        self.assertEqual(p['edges'],{'Pd':24350})
        self.assertEqual(len(p['schedule']),4)
        self.assertTrue(p['diagnostic'])
        for change in [dict(scans=['6cn8xf']),dict(scans=['wrong']),dict(systems=['FeO','Pd']),
                       dict(scans=['i6gr8e']*2),dict(systems=['Pd']*2),dict(systems=['Cu']),
                       dict(repeats=True),dict(repeats=2),dict(repeats=3.0),dict(command='anything'),
                       dict(base='M10'),dict(track='solver'),dict(agent='../<input>'),
                       dict(author='../guest'),dict(hypothesis=''),dict(title='  ')]:
            with self.subTest(change),self.assertRaises(ValueError):
                b.plan(dict(req,**change))

    def test_solver_and_implementation(self):
        req = dict(self.request,changes=[{'response':'schur'}],track='solver')
        p = b.plan(req)
        self.assertEqual([item['role'] for item in p['branches']],['base','a'])
        self.assertEqual(p['branches'][1]['parents'],[p['branches'][0]['hash']])
        self.assertEqual(p['branches'][0]['inputs'],p['branches'][1]['inputs'])
        self.assertEqual(b.plan(dict(req,changes=[{'response':'stock'}],track='implementation'))['track'],'implementation')
        for changes in [[],[{'response':'blas'}],[{'response':'stock','hole':'none'}],
                        [{'response':'stock'},{'response':'schur'}],[{'potential':'scf'}],
                        [{'response':'schur'}],[{'hole':'other'}],[{'response':'../../stock'}]]:
            with self.subTest(changes),self.assertRaises(ValueError):
                b.plan(dict(req,changes=changes,track='implementation'))
        actual = b.matches('Pd','implementation','M02')
        self.assertIn('M01',[x['id'] for x in actual])
        self.assertNotIn('M03',[x['id'] for x in actual])
        self.assertIn('M03',[x['id'] for x in b.matches('Pd','solver','M02')])
        with self.assertRaises(ValueError):
            b.matches(system='nomatch')

    def test_graph_is_dispatched_and_tampering_rejected(self):
        plan = b.plan(self.request)
        base,a,hole,combined = plan['branches']
        self.assertNotEqual(base['inputs'],hole['inputs'])
        self.assertEqual(base['inputs'],a['inputs'])
        self.assertEqual(combined['parents'],[a['hash'],hole['hash']])
        self.assertEqual(plan['total'],288)
        self.assertEqual(dispatch(base)[1]['fms'],'blas/fms')
        self.assertEqual(dispatch(a)[1]['fms'],'schur/fms')
        for field,val in [('inputs',['fms']),('inputs',['experiment']),('program','unapproved/fms')]:
            bad=deepcopy(a)
            next(n for n in bad['graph'] if n['id']=='fms')[field]=val
            with self.assertRaises(ValueError):
                dispatch(bad)
        changed=b.plan(dict(self.request,changes=[{'potential':'scf'}]))['branches'][-1]
        pot=next(n for n in changed['graph'] if n['id']=='pot')
        self.assertEqual(pot['iteration']['limit'],35)
        self.assertIn(b'SCF 4.0 0 35', b.deck('Pd',changed['components']))

    def test_invalid_spectra(self):
        raw = [[7112+i,1.] for i in range(45)]
        self.assertEqual(b.normalized(raw,7112),[1.]*121)
        for bad in [raw[:40],raw+[raw[-1]],raw[:-1]+[[7160,math.inf]],raw[::-1],
                    [[x,-v] for x,v in raw],[[x,0] for x,v in raw]]:
            with self.assertRaises(ValueError):
                b.normalized(bad,7112)


class BranchReplay(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data=b.registry()
        cls.report=next(r for r in cls.data['records'] if r['request']==b.read(b.STORE/'examples/hole-solver.json'))

    def test_rescore_against_frozen_and_references(self):
        report=b.verify(self.report)
        self.assertEqual(len(report['trials']),24)
        ref=b.read(ROOT/'reference/xas-k.json')
        for run in report['runs']:
            self.assertEqual(set(run['stats']),{'FeO','Pd','all'})
            case_errors=[]
            for system in ('FeO','Pd'):
                stats=run['stats'][system]
                y=stats['mu']
                self.assertAlmostEqual(math.fsum(y[1:-1])+(y[0]+y[-1])/2,120)
                base=b.read(ROOT/'submissions'/(run['preset']+'.json'))['systems'][system]['mu']
                self.assertLessEqual(max(abs(a-c) for a,c in zip(y,base)),.00002)
                errors={s['id']:sum(abs(a-c) for a,c in zip(y,s['mu']))/121
                        for s in ref['systems'][system]['scans']}
                for key in errors:
                    self.assertAlmostEqual(errors[key],stats['scanErrors'][key])
                case_errors.append(mean(errors.values()))
            self.assertAlmostEqual(run['stats']['all']['error'],mean(case_errors))
        self.assertFalse(report['decision']['admitted'])
        self.assertFalse(report['decision']['application'])
        self.assertEqual(report['decision']['status'],'rejected')
        self.assertEqual(report['runs'][-1]['stats']['all']['flatWins'],6)

    def test_interaction_is_paired(self):
        r=self.report
        for i in range(3):
            for k in ['error','seconds','memoryMiB']:
                a,b1,c,d=(x['stats']['all']['trials'][i][k] for x in r['runs'])
                self.assertAlmostEqual(r['interaction']['all']['trials'][i][k],d-b1-c+a)
        for run in r['runs']:
            actual=[sum(t['wall'] for t in r['trials'] if
                        t['role']==run['role'] and t['repeat']==i) for i in [1,2,3]]
            self.assertAlmostEqual(run['stats']['all']['seconds'],median(actual))
        self.assertEqual(len([p for p in r['pairs'] if p['fixedPhysics']]),2)

    def test_forgery_missing_evidence_and_unearned_acceptance(self):
        def change(fn):
            copied=deepcopy(self.report)
            fn(copied)
            return copied
        edits = [
            lambda x:x['decision'].update(application=True),
            lambda x:x['decision'].update(numerical=1),
            lambda x:x['decision']['reasons'].pop(),
            lambda x:x['request'].update(author='guest'),
            lambda x:x['request'].update(track='solver'),
            lambda x:x['plan']['branches'][-1]['parents'].pop(),
            lambda x:x['plan']['branches'][1]['tags'].update(systems=['Pd']),
            lambda x:x['plan'].update(protocol='XAS-K/new'),
            lambda x:x['trials'].pop(),
            lambda x:x['trials'].reverse(),
            lambda x:x['trials'][0].update(system='Pd'),
            lambda x:x['trials'][0].update(schurCalls=3),
            lambda x:x['trials'][0].update(wall=-1),
            lambda x:x['trials'][0]['raw'][0].__setitem__(0,0),
            lambda x:x['trials'][0]['raw'][80].__setitem__(1,math.nan),
            lambda x:x['trials'][0]['stages'].pop('pot'),
            lambda x:x['trials'][0]['stages']['fms'].update(memoryMiB=0),
            lambda x:x['trials'][0]['stages']['fms'].update(seconds=1.0),
            lambda x:x['environment']['threads'].update(OMP_NUM_THREADS='4'),
            lambda x:x['environment']['binaries'].pop('blas/fms'),
            lambda x:x['runs'][0]['stats']['all'].update(error=.00001),
            lambda x:x['runs'][1]['stats']['FeO']['scanErrors'].clear(),
            lambda x:x['interaction']['all'].update(seconds=0.),
            lambda x:x['pairs'][0].update(maxDelta=0),
            lambda x:x.update(proof='0'*64)]
        for index,fn in enumerate(edits):
            with self.subTest(index),self.assertRaises(ValueError):
                b.verify(change(fn))

    def test_rehashed_locked_batch(self):
        copied=deepcopy(self.report)
        copied['trials'][0]['stages']['pot']['memoryMiB']+=1
        altered=b.evaluate(copied['request'],copied['plan'],copied['environment'],copied['trials'])
        self.assertNotEqual(altered['id'],self.report['id'])
        with self.assertRaisesRegex(ValueError,'开发批次'):
            b.verify(altered)

    def test_export_roundtrip_and_ordinary_cli(self):
        # JS JSON.stringify represents 4.0 as 4.
        landed=json.loads(json.dumps(self.report),parse_float=lambda v:int(float(v)) if
                          float(v).is_integer() else float(v))
        self.assertEqual(b.verify(landed),self.report)
        result_path=b.STORE/'records'/(self.report['id']+'.json')
        command=[sys.executable,'-B',str(ROOT/'tools/branches.py')]
        checked=json.loads(subprocess.check_output([*command,'verify',str(result_path)]))
        self.assertEqual(checked['check'],'portable-replay')
        changed=json.loads(subprocess.check_output([*command,'fork',str(result_path),'--role','ab',
                '--author','guest','--agent','client','--title','Test fixed solver',
                '--hypothesis','Keep the same physical model','--change','response=stock']))
        self.assertEqual(changed['author'],'guest')
        self.assertEqual(changed['base'],'M06')
        self.assertEqual(changed['parent']['id'],self.report['id'])
        self.assertEqual(b.plan(changed)['branches'][0]['parents'],[self.report['runs'][-1]['hash']])
        draft=dict(request=changed,id='branch-'+('a'*20))
        b.check_ancestry(draft,{self.report['id']:self.report})
        with self.assertRaises(ValueError):
            b.check_ancestry(draft,{})
        changed['parent']['hash']='a'*64
        with self.assertRaises(ValueError):
            b.check_ancestry(draft,{self.report['id']:self.report})

    def test_local_run_rejects_missing_binary_and_overwrite(self):
        with tempfile.TemporaryDirectory(dir=self.tempdir()) as path:
            folder=Path(path)/'failed'
            with self.assertRaisesRegex(ValueError,'模块'):
                b.run(self.report['request'],folder,Path(path))
            self.assertEqual(b.read(folder/'failure.json')['state'],'failed')
            with self.assertRaisesRegex(ValueError,'非空'):
                b.run(self.report['request'],folder,Path(path))
            with self.assertRaises((FileNotFoundError,ValueError)):
                b.verify(self.report,folder)

    @staticmethod
    def tempdir():
        path=ROOT/'.local'/'branch-tests'
        path.mkdir(parents=True,exist_ok=True)
        return path


class ExtensionContract(unittest.TestCase):
    def test_external_manifest_is_declarative_and_operator_pinned(self):
        with tempfile.TemporaryDirectory(dir=BranchReplay.tempdir()) as folder:
            store=Path(folder)
            entry=store/'implementations'
            (entry/'testlu').mkdir(parents=True)
            src=entry/'testlu'/'adapter.cc'
            src.write_text('// Interface fixture only. No solver is executed.')
            item=dict(id='testlu',name='Test LU',stage='response',interface='FEFF10/fms@1',
                      language='C++',method='lu',precision='complex128',maintainer='xiaruizhan',
                      contract='Fixed operator, all downstream FEFF files.',source={'adapter.cc':b.sha(src)})
            path=entry/'testlu.json'
            write(path,item)
            ext=b.implementations(store,b.read)['testlu']
            exe=store/'.build'/'testlu'/'fms'
            exe.parent.mkdir(parents=True)
            exe.write_text('test file, never launched')
            node=dict(components={'response':'testlu'},implementation=ext)
            paths={'testlu/fms':exe}
            with self.assertRaisesRegex(ValueError,'批准'):
                authorize(node,paths,store)
            approved=store/'.build'/'approved'
            approved.mkdir()
            write(approved/'testlu.json',b.local_pin(ext,store))
            authorize(node,paths,store)
            exe.write_text('different')
            with self.assertRaisesRegex(ValueError,'批准'):
                authorize(node,paths,store)
            src.write_text('changed')
            with self.assertRaisesRegex(ValueError,'源码'):
                b.implementations(store,b.read)
            for update in [dict(source={'../secret':'a'*64}),dict(command='echo'),
                           dict(interface='free-form'),dict(method='bad'),dict(maintainer='../guest')]:
                path.write_text(json.dumps(dict(item,**update)))
                with self.subTest(update),self.assertRaises(ValueError):
                    b.implementations(store,b.read)


if __name__=='__main__':
    unittest.main()
