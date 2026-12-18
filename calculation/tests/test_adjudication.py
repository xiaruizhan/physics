"""Synthetic cases live in an isolated checkout. No reviewer or approval is created."""
from copy import deepcopy
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT/'tools'), str(ROOT/'tests')]
import adjudication as a
import contributions as c
import test_contributions as h


class AdjudicationTests(unittest.TestCase):
    def setUp(self):
        tmp = ROOT/'.local'/'adjudication-tests'
        tmp.mkdir(parents=True, exist_ok=True)
        case = tempfile.TemporaryDirectory(dir=tmp)
        self.addCleanup(case.cleanup)
        self.directory = Path(case.name)
        self.repo = self.directory/'checkout'
        self.store = self.repo/'contributions'
        self.store.mkdir(parents=True)
        boundary = patch.object(a, 'REPOSITORY', self.repo)
        boundary.start()
        self.addCleanup(boundary.stop)
        self.path = self.directory/'record.json'
        self.operator = 'test-maintainer'
        self.key = 'new'
        h.ContributionTests.sample(self)
        # Remove the regression in the shared fixture for the passing transport case.
        result = h.get(self.store, self.key)
        run = c.parse((self.store/self.key/'evidence/run.json').read_bytes())
        run['trials'][0]['test-system'].update(values=[3.], seconds=.8)
        result['details']['evidence'] = h.store_blob(self.store, self.key, 'evidence/run.json', run)
        h.save(self.store, result)

    def add_review(self, key, role, verdict='support'):
        subject = h.get(self.store, self.key)
        reviewer = 'test-' + key
        evidence = h.store_blob(self.store, key, 'evidence/check.json', dict(fake=key))
        details = dict(result=c.ref(subject), role=role, verdict=verdict, rationale='Isolated test only',
                       evidence=evidence, attestation='https://github.com/example/fixture/commit/'+c.digest(key)[:40])
        item = h.source_item(key, 'review', subject['contract'], subject['tags'], details, author=reviewer)
        item['roles'] = {reviewer:['reviewer']}
        h.save(self.store, item)

    def prepare(self, dev=False):
        if dev:
            self.store = self.repo/'dev'
            shutil.copytree(c.STORE, self.store)
            self.key = 'schur-check'
        for role in c.REVIEW_ROLES:
            self.add_review('review-'+role, role)
        self.record = a.draft(c.registry(self.store), self.key, self.operator)
        for row in self.record['identities']:
            row['verified'] = True
        subject = h.get(self.store, self.key)
        task = h.get(self.store, subject['details']['task']['id'])
        truth = dict.fromkeys(a.TRUTH, True)
        metrics = ['mae']
        if dev:
            base = c.parse((ROOT/'benchmark/experiment.json').read_bytes())
            truth = dict.fromkeys(base['independentTruth'], True)
            metrics = base['required']
        groups = task['tags']['systems']
        self.material = dict(
            policy=dict(release='independent', protocol=task['details']['protocol'], registeredBeforeRun=True,
                        quantile=.95, required=metrics, limits={s:dict.fromkeys(metrics,2.) for s in groups},
                        resources={'small':dict(memoryMiB=32., failureRate=.02)}),
            experiment=dict(cohort=c.digest('test cohort'), independentTruth=truth,
                            bounds={s:dict.fromkeys(metrics,1.) for s in groups}),
            contribution=dict(dict.fromkeys(a.METHOD,True), rationale='Temporary synthetic fixture'),
            budget=dict(baseline=subject['details']['baseline'], paired=True, noCriticalRegression=True,
                        scales={'small':dict(seconds=.8, baselineSeconds=1., memoryMiB=12., failureRate=0.)}))
        self.seal()

    def seal(self):
        for key in a.SECTIONS:
            envelope = dict(kind=key, subject=self.record['task' if key=='policy' else 'subject'],
                            data=self.material[key])
            if key in ('budget','experiment'):
                envelope['policySHA256'] = self.record['policy']['sha256']
            file = self.directory/(key+'.json')
            file.write_bytes(c.encode(envelope))
            self.record[key] = dict(path=file.name, sha256=c.sha(file.read_bytes()))

    def run_case(self, record=None):
        self.path.write_bytes(c.encode(record or self.record))
        return a.adjudicate(self.path, self.operator, self.store)

    def test_public_projection_is_pure_and_cli_not_authorization(self):
        registry = c.registry()
        snapshot = deepcopy(registry)
        checks = a.public_checks(registry)
        self.assertEqual(registry, snapshot)
        command = [sys.executable, '-B', str(ROOT/'tools/adjudication.py')]
        self.assertEqual(json.loads(subprocess.check_output(command+['public'])), checks)
        for key in ('blas-check','schur-check'):
            self.assertEqual(checks[key]['stage'], 'development')
            self.assertEqual(checks[key]['missingReviews'], c.REVIEW_ROLES)
            self.assertFalse(checks[key]['scientific'] or checks[key]['application'])
        sample = json.loads(subprocess.check_output(command+['draft','blas-check','--maintainer','guest']))
        self.assertTrue(all(sample[k] is None for k in a.SECTIONS))
        proc = subprocess.run(command+['check',str(c.STORE/'blas-check/manifest.json'),'--maintainer','guest'],
                              capture_output=True)
        self.assertEqual(proc.returncode, 2)
        self.assertIn('仓库外', json.loads(proc.stderr)['error'])

    def test_external_candidate_can_pass_but_registry_stays_pending(self):
        self.prepare()
        original = c.registry(self.store)
        self.assertEqual(a.public_checks(original)[self.key]['stage'], 'identity')
        verdict = self.run_case()
        self.assertTrue(verdict['recommendationOnly'])
        self.assertTrue(verdict['scientific'] and verdict['application'])
        self.assertEqual(verdict['review']['reviewed'], 6)
        self.assertEqual(verdict['applicationBlockers'], [])
        self.assertEqual(c.registry(self.store), original)
        self.assertTrue(all(not x['authenticated'] for x in original['reviews']))

    def test_frozen_development_record_never_qualifies(self):
        self.prepare(dev=True)
        decision = self.run_case()
        self.assertEqual(decision['review']['reviewed'], 6)
        self.assertFalse(decision['scientific'] or decision['application'])
        self.assertIn('development', decision['experiment']['reasons'])

    def test_unsatisfied_or_negative_reviews_cannot_be_outvoted(self):
        self.prepare()
        unsigned = deepcopy(self.record)
        unsigned['identities'][0]['verified'] = False
        decision = self.run_case(unsigned)
        self.assertIn('identity', decision['blockers'])
        self.assertFalse(decision['scientific'])
        for verdict in ('reject','inconclusive'):
            key = 'dispute-'+verdict
            self.add_review(key,'code',verdict)
            record = deepcopy(self.record)
            dissent = a.draft(c.registry(self.store),self.key,self.operator)['identities']
            record['identities'] = [dict(r,verified=True) for r in dissent]
            decision = self.run_case(record)
            self.assertEqual(decision['review']['reviewed'],6)
            self.assertIn(key, decision['review']['objections'])
            self.assertFalse(decision['scientific'])
            shutil.rmtree(self.store/key)

    def test_wrong_identity_signature_or_bound_artifact(self):
        self.prepare()
        for name,value in [('reviewer','someone'),('commit',None),('role','different'),
                           ('subject',self.record['task']),('evidence','0'*64),
                           ('review',dict(id='review-code',sha256='1'*64)),('verified',1)]:
            edited = deepcopy(self.record)
            edited['identities'][0][name] = value
            with self.subTest(name), self.assertRaises(ValueError):
                self.run_case(edited)
        for change in [dict(scientific=True), dict(maintainer='outside'),
                       dict(subject=dict(self.record['subject'],sha256='0'*64))]:
            with self.assertRaises(ValueError):
                self.run_case(dict(self.record, **change))
        for actor in ('OUTSIDE', 'test-review-code'):
            self.operator = actor
            with self.assertRaisesRegex(ValueError,'利益'):
                self.run_case(dict(self.record,maintainer=actor))

    def test_altered_evidence_and_moving_policy(self):
        self.prepare()
        path = self.directory/'experiment.json'
        data = c.parse(path.read_bytes())
        data['subject']['sha256'] = '0'*64
        path.write_bytes(c.encode(data))
        with self.assertRaisesRegex(ValueError, '附件摘要'):
            self.run_case()
        self.record['experiment']['sha256'] = c.sha(path.read_bytes())
        with self.assertRaisesRegex(ValueError,'未绑定'):
            self.run_case()
        self.seal()
        path = self.directory/'policy.json'
        changed = c.parse(path.read_bytes())
        changed['data']['limits']['test-system']['mae'] = 1000.
        path.write_bytes(c.encode(changed))
        self.record['policy']['sha256'] = c.sha(path.read_bytes())
        with self.assertRaisesRegex(ValueError,'阈值版本'):
            self.run_case()

    def test_empty_review_file_even_when_maintainer_has_confirmed_the_identity(self):
        self.prepare()
        claim = h.get(self.store, 'review-code')
        claim['details']['evidence'] = h.store_blob(self.store, 'review-code', 'evidence/check.json', {})
        h.save(self.store, claim)
        blank = a.draft(c.registry(self.store), self.key, self.operator)
        self.record['identities'] = [dict(i, verified=True) for i in blank['identities']]
        with self.assertRaisesRegex(ValueError,'非空'):
            self.run_case()

    def test_missing_evidence_substance_and_tight_threshold(self):
        self.prepare()
        for key in ('experiment','contribution','budget'):
            decision = self.run_case(dict(self.record, **{key:None}))
            self.assertFalse(decision['scientific'])
            self.assertIn(key,decision['blockers'])
        origin = deepcopy(self.material)
        for value in (False, -1., 2.1, None):
            self.material['experiment']['bounds']['test-system']['mae'] = value
            self.seal()
            decision = self.run_case()
            self.assertIn('test-system/mae',decision['blockers'])
            self.assertFalse(decision['scientific'])
        self.material = origin
        self.material['contribution'].update(newArchitecture=False,newPhysics=False,meaningfulAccuracyGain=False)
        self.seal()
        self.assertIn('noSubstantiveContribution', self.run_case()['blockers'])

    def test_cost_regression_blocks_application_and_missing_budget_blocks_both(self):
        self.prepare()
        original = deepcopy(self.material)
        for key,value,reason in [('seconds',1.2,'allScalesNonSlower'), ('memoryMiB',33.,'memoryWithinBudget'),
                                 ('failureRate',.1,'failureRateWithinBudget'), ('seconds',1.,'strictGain')]:
            self.material = deepcopy(original)
            self.material['budget']['scales']['small'][key] = value
            self.seal()
            verdict = self.run_case()
            self.assertTrue(verdict['scientific'])
            self.assertFalse(verdict['application'])
            self.assertIn(reason, verdict['applicationBlockers'])
        self.material['budget']['scales'] = {}
        self.seal()
        self.assertIn('incompleteBudget', self.run_case()['blockers'])


if __name__ == '__main__':
    unittest.main()
