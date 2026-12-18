"""Exercise local queue, browser transport and private archive separation without launching FEFF."""
from http.client import HTTPConnection
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from threading import Event, Thread
from unittest.mock import patch
import io
import json
import os
import sys
import tempfile
import time
import unittest
import zipfile

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'tools'))

import branches
from workbench import Jobs


def await_state(jobs, key, states):
    until=time.monotonic()+5
    while time.monotonic()<until:
        info=jobs.request('branch-get',dict(id=key))
        if info['state'] in states:
            return info
        time.sleep(.01)
    raise AssertionError(info)


class BranchAPI(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data=branches.registry()
        cls.request=branches.read(branches.STORE/'examples/hole-solver.json')
        cls.report=next(v for v in cls.data['records'] if v['request']==cls.request)

    def setUp(self):
        directory=Path(os.environ.get('OFP_TEST_TMP',ROOT/'.local/branch-tests'))
        directory.mkdir(parents=True,exist_ok=True)
        self.temp=tempfile.TemporaryDirectory(dir=directory)
        self.addCleanup(self.temp.cleanup)
        self.home=Path(self.temp.name)
        self.jobs=Jobs(self.home)
        self.addCleanup(self.jobs.executor.shutdown)

    def test_public_replay_and_strict_ids(self):
        self.assertEqual(self.jobs.request('branch-list',{}),[])
        self.assertEqual(self.jobs.request('branch-plan',self.request),self.report['plan'])
        self.assertEqual(self.jobs.request('branch-verify',dict(report=self.report)),self.report)
        for action,payload in [
            ('branch-list',dict(private=True)),
            ('branch-start',dict(self.request,path='not-allowed')),
            ('branch-get',dict(id='../')),
            ('branch-cancel',dict(id='0'*20)),
            ('branch-verify',dict(report=dict(self.report,decision={}))),
            ('branch-submit',dict(id='0'*20,author=None)),
            ('branch-import',dict(id='0'*20))]:
            with self.subTest(action),self.assertRaises(ValueError):
                self.jobs.request(action,payload)
        self.assertFalse(self.jobs.branches.outbox.exists())

    def test_shared_queue_limit_and_cancel_before_start(self):
        paused=Event()
        self.addCleanup(paused.set)
        self.jobs.executor.submit(paused.wait,4)
        rows=[self.jobs.request('branch-start',self.request) for _ in range(4)]
        self.assertTrue(all(r['state']=='queued' for r in rows))
        self.assertEqual(len(self.jobs.events),4)
        with self.assertRaisesRegex(ValueError,'队列'):
            self.jobs.request('start',dict(name='Standard',model='M05',material='FeO',edge=7112))
        for row in rows:
            info=self.jobs.request('branch-cancel',dict(id=row['id']))
            self.assertEqual(info['state'],'cancelled')
            self.assertIsNone(info['report'])
        self.assertFalse(self.jobs.events)
        self.assertEqual(len(self.jobs.request('branch-list',{})),4)
        paused.set()

    def test_cancel_during_execution(self):
        started=Event()
        def blocking(request,folder,home,progress,cancel):
            progress(dict(completed=2,total=288,repeat=1,role='base',system='FeO',stage='pot',state='running'))
            started.set()
            cancel.wait(4)
            if cancel.is_set():
                raise InterruptedError('cancelled')
            raise RuntimeError('no cancellation')
        with patch('branches.run',side_effect=blocking):
            row=self.jobs.request('branch-start',self.request)
            self.assertTrue(started.wait(2))
            active=self.jobs.request('branch-get',dict(id=row['id']))
            self.assertEqual(active['progress']['stage'],'pot')
            self.jobs.request('branch-cancel',dict(id=row['id']))
            ended=await_state(self.jobs,row['id'],['cancelled'])
            self.assertIsNone(ended['report'])
            with self.assertRaisesRegex(ValueError,'完成'):
                self.jobs.request('branch-submit',dict(id=row['id'],author=self.request['author']))

    def test_failure_persisted_and_retry_is_new_job(self):
        ids=[]
        for _ in range(2):
            key=self.jobs.request('branch-start',self.request)['id']
            ids.append(key)
            failed=await_state(self.jobs,key,['failed'])
            self.assertIn('模块',failed['error'])
        self.assertNotEqual(*ids)
        prior=self.jobs.request('branch-list',{})
        self.assertEqual(len(prior),2)
        self.assertTrue(all('report' not in r for r in prior))
        restored=Jobs(self.home)
        self.addCleanup(restored.executor.shutdown)
        self.assertEqual(restored.request('branch-list',{}),prior)
        path=restored.branches.folder(ids[0])/'info.json'
        path.write_text(json.dumps(dict(branches.read(path),state='running')))
        restarted=restored.request('branch-get',dict(id=ids[0]))
        self.assertEqual(restarted['state'],'interrupted')

    def http(self):
        jobs=self.jobs
        class Handler(BaseHTTPRequestHandler):
            def do_GET(self):jobs.api(self)
            def do_POST(self):jobs.api(self)
            def log_message(self,*args):pass
        server=ThreadingHTTPServer(('127.0.0.1',0),Handler)
        self.addCleanup(server.server_close)
        self.addCleanup(server.shutdown)
        Thread(target=server.serve_forever,daemon=True).start()
        def send(name,value=None,origin=None):
            conn=HTTPConnection('127.0.0.1',server.server_port,timeout=4)
            headers={'Content-Type':'application/json'}
            if origin:
                headers['Origin']=origin
            try:
                conn.request('GET' if value is None else 'POST','/api/xas/'+name,
                             None if value is None else json.dumps(value).encode(),headers)
                resp=conn.getresponse()
                raw=resp.read()
                if resp.headers['Content-Type'].startswith('application/json'):
                    raw=json.loads(raw)
                return resp.status,raw
            finally:
                conn.close()
        return send

    def test_http_plan_replay_and_loopback(self):
        send=self.http()
        self.assertEqual(send('branch-plan',self.request),(200,self.report['plan']))
        self.assertEqual(send('branch-verify',dict(report=self.report)),(200,self.report))
        self.assertEqual(send('branch-list',{}),(200,[]))
        self.assertEqual(send('branch-plan',self.request,'https://outside.example')[0],400)
        self.assertEqual(send('branch-get',dict(id='x'))[0],400)
        self.assertEqual(send('branch-archive/'+('1'*20))[0],400)

    @unittest.skipUnless(os.environ.get('OFP_TEST_ARCHIVE'),'needs separate, private FEFF archive')
    def test_verified_archive_to_local_outbox(self):
        source=Path(os.environ['OFP_TEST_ARCHIVE'])
        imported=self.jobs.branches.import_archive(source)
        self.assertEqual(self.jobs.branches.import_archive(source),imported)
        payload=dict(id=imported['id'])
        self.assertEqual(self.jobs.request('branch-get',payload)['report'],self.report)
        owner=self.request['author']
        send=self.http()
        self.assertEqual(send('branch-submit',dict(**payload,author='guest'))[0],400)
        self.assertEqual(send('branch-outbox/'+imported['id'])[0],400)
        code,saved=send('branch-submit',dict(**payload,author=owner))
        self.assertEqual(code,200)
        self.assertEqual(saved['submission']['state'],'outbox')
        self.assertFalse(saved['submission']['public'])
        self.assertEqual(send('branch-submit',dict(**payload,author=owner)),(200,saved))
        self.assertEqual(send('branch-outbox/'+imported['id']),(200,self.report))
        archive=send('branch-archive/'+imported['id'])
        self.assertEqual(archive[0],200)
        with zipfile.ZipFile(io.BytesIO(archive[1])) as zipped:
            self.assertEqual(len(zipped.namelist()),4+4*24)
            self.assertIn('3/ab/Pd/xmu.dat',zipped.namelist())
        submitted=(self.jobs.branches.outbox/saved['submission']['file']).read_text()
        for forbidden in ('/Users/','/home/','.xdi','.cif','file://','log.txt','experiment.xdi'):
            self.assertNotIn(forbidden,submitted)
        path=self.jobs.branches.folder(imported['id'])/'evidence/1/base/FeO/log.txt'
        with path.open('a') as f:
            f.write('modified')
        self.assertEqual(send('branch-submit',dict(**payload,author=owner))[0],400)
        self.assertEqual(send('branch-outbox/'+imported['id'])[0],400)
        self.assertEqual(send('branch-archive/'+imported['id'])[0],400)


if __name__=='__main__':
    unittest.main()
