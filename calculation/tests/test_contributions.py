"""Repository integration, portability, review and failure paths. No contributor code executes."""
from copy import deepcopy
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
import zipfile

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'tools'))
import contributions as c


def source_item(key,kind,contract,tags,details,author='outside'):
    return dict(id=key,schema=c.VERSION,version=1,kind=kind,title=key,summary='Test fixture',
                license='Test only',author=author,roles={author:['implementation']},agent='human',
                contract=contract,tags=tags,details=details,source=[],parents=[])


def store_blob(store,key,name,content):
    data=content if type(content) is bytes else c.encode(content)
    path=store/key/name
    path.parent.mkdir(exist_ok=True,parents=True)
    path.write_bytes(data)
    return dict(path='contributions/'+key+'/'+name,sha256=c.sha(data))


def save(store,item):
    path=store/item['id']
    path.mkdir(exist_ok=True,parents=True)
    (path/'manifest.json').write_bytes(c.encode(item))
    return c.ref(item)


def get(store,key):
    return c.parse((store/key/'manifest.json').read_bytes())


def port(key,unit='eV',shape='scalar'):
    return dict(quantity=key,unit=unit,shape=shape)


def contract(ins,outs):
    return dict(inputs=ins,outputs=outs,conditions={'basis':'test','spin':'zero'})


class ContributionTests(unittest.TestCase):
    def setUp(self):
        tmp=Path(os.environ.get('OFP_TEST_TMP',ROOT/'.local/branch-tests'))
        tmp.mkdir(parents=True,exist_ok=True)
        directory=tempfile.TemporaryDirectory(dir=tmp)
        self.addCleanup(directory.cleanup)
        self.tmp=Path(directory.name)
        self.store=self.tmp/'contributions'
        self.store.mkdir()

    def use_repository(self):
        shutil.copytree(c.STORE,self.store,dirs_exist_ok=True)

    def test_task_derived_architecture_cannot_change_identity(self):
        self.use_repository()
        task=get(self.store,'xas-window')
        item=get(self.store,'feff-fsr')
        item.update(id='from-window',version=2,parents=[c.ref(item)])
        item['details']['task']=c.ref(task)
        save(self.store,item)
        c.registry(self.store)
        item['details']['task']['sha256']='0'*64
        save(self.store,item)
        with self.assertRaises(ValueError):
            c.registry(self.store)
        item['details']['task']=c.ref(task)
        item['contract']['conditions']['temperature']='changed'
        save(self.store,item)
        with self.assertRaises(ValueError):
            c.registry(self.store)

    def test_real_cpp_baseline_is_replayed(self):
        data=c.registry()
        records={r['implementation']:r for r in data['results'] if r['id'] in ('blas-check','schur-check')}
        old=records['blas-fsr']
        new=records['schur-fsr']
        self.assertEqual(new['status'],'replayed')
        self.assertEqual(new['timingStatus'],'archived')
        self.assertAlmostEqual(old['metrics']['mae'],.4465987190256836)
        self.assertAlmostEqual(new['metrics']['mae'],.4465987367081869)
        self.assertAlmostEqual(new['comparison']['delta']['seconds'],.15697837551124394)
        self.assertEqual(new['comparison']['baseline'],old['id'])
        self.assertIn('seconds',new['comparison']['regressions'])
        self.assertTrue(all(v>0 for v in new['comparison']['pairedSeconds']))
        self.assertIn('experiment',new['missingReviews'])
        self.assertFalse(new['scientific'])
        item=next(i for i in data['items'] if i['id']=='schur-projector')
        self.assertEqual(item['source'][0]['language'],'C++17')
        self.assertGreater(item['source'][0]['bytes'],0)
        self.assertIn('xas-window',[r['task'] for r in c.match(data,'schur-fsr')['matches']])
        self.assertIn('schur-fsr',[r['implementation'] for r in c.match(data,'xas-window')['matches']])

    def test_init_and_pack_without_execution(self):
        marker=self.tmp/'should-not-exist'
        src=self.tmp/'kernel.py'
        src.write_text('from pathlib import Path\nPath('+repr(str(marker))+').touch()')
        key='independent-port'
        created=c.initialize(key,src,'Python','reader','New LU','Keep the operator fixed','Test only',output=self.tmp)
        self.assertEqual(created['status'],'source-only')
        folder=self.tmp/key
        pair=self.tmp/'new.zip'
        info=c.pack(folder,pair)
        self.assertEqual(info['sha256'],c.sha(pair.read_bytes()))
        self.assertEqual(len(info['files']),2)
        data=c.registry(addition=pair)
        item=next(i for i in data['items'] if i['id']==key)
        self.assertEqual(item['source'][0]['language'],'Python')
        self.assertEqual(item['source'][0]['path'],'contributions/independent-port/src/kernel.py')
        self.assertEqual(item['parents'][0]['id'],'schur-projector')
        self.assertNotIn(key,[r['implementation'] for r in data['results']])
        proc=subprocess.run([sys.executable,'-B',str(ROOT/'tools/contributions.py'),'verify',str(pair)],
                            check=True,capture_output=True,text=True)
        self.assertFalse(json.loads(proc.stdout)['codeExecuted'])
        self.assertFalse(marker.exists())
        (folder/'src/kernel.py').write_text('mutated')
        with self.assertRaisesRegex(ValueError,'摘要'):
            c.registry(addition=folder)

    def test_private_or_unsigned_sources_and_wrong_pins(self):
        self.use_repository()
        original=get(self.store,'schur-projector')
        for change in [dict(source=[]),dict(source=[dict(original['source'][0],path='../../private')]),
                       dict(source=[dict(original['source'][0],path='.local/reviews.sqlite')]),
                       dict(source=[dict(original['source'][0],sha256='0'*64)]),
                       dict(signed=True),dict(author='outside'),dict(identityVerified=True)]:
            save(self.store,dict(original,**change))
            with self.subTest(change),self.assertRaises(ValueError):
                c.registry(self.store)

    def test_external_architecture_replay_from_empty_template(self):
        self.use_repository()
        source=self.tmp/'solver.jl'
        source.write_text('# Test metadata only, never run')
        key='independent'
        c.initialize(key,source,'Julia','reader','Port','Interface fixture','test',
                     template='feff-fsr',output=self.store,store=self.store,build='Local Julia environment')
        data=c.registry(self.store)
        self.assertIn('xas-window',[r['task'] for r in c.match(data,key)['matches']])
        template=c.prediction_template('xas-window',key,self.store)
        self.assertEqual(len(template['trials']),3)
        self.assertEqual(template['trials'][0]['Pd']['values'],[])
        path=self.tmp/'run.json'
        path.write_bytes(c.encode(template))
        def attach():
            return c.attach_result('port-measurement',path,'reader','Recheck','Temporary test fixture',
                                   'Test only',output=self.store,store=self.store)
        with self.assertRaises(ValueError):
            attach()
        self.assertFalse((self.store/'port-measurement').exists())
        # Existing public values are used only to exercise the transport, never added to the public registry.
        record=next(v for v in data['results'] if v['implementation']=='blas-fsr')
        original=c.parse((ROOT/'submissions/M05.json').read_bytes())
        template['environment']=dict(platform='test',hardware='test',threads=1,batch='fixture')
        for i,trial in enumerate(template['trials']):
            for system,row in trial.items():
                row.update(values=original['systems'][system]['mu'],
                           seconds=record['bySystem'][system]['times'][i],
                           memoryMiB=record['bySystem'][system]['memoryMiB'])
        path.write_bytes(c.encode(template))
        result=attach()
        self.assertAlmostEqual(result['metrics']['mae'],record['metrics']['mae'],places=6)
        self.assertEqual(result['timingStatus'],'reported')
        self.assertFalse(result['scientific'])
        self.assertFalse(result['application'])
        with self.assertRaises(ValueError):
            attach()

    def test_repository_template_is_current(self):
        expected=c.prediction_template('xas-window','schur-fsr')
        self.assertEqual(c.parse((c.STORE/'xas-predictions.template.json').read_bytes()),expected)

    def test_grouped_declarations_across_directories_and_zip(self):
        self.sample()
        system=self.store/'system'
        observable=self.store/'energy'
        with self.assertRaisesRegex(ValueError,'登记体系'):
            c.registry(addition=system)
        with self.assertRaisesRegex(ValueError,'登记体系'):
            c.registry(addition=observable)
        grouped=c.registry(addition=[system,observable])
        self.assertEqual({item['id'] for item in grouped['items']}-{item['id'] for item in c.registry()['items']},
                         {'system','energy'})
        command=[sys.executable,'-B',str(ROOT/'tools/contributions.py')]
        bundle=self.tmp/'group.zip'
        info=json.loads(subprocess.check_output([*command,'pack',str(observable),str(system),'--out',str(bundle)]))
        self.assertEqual(len(info['files']),3)
        # Same bytes even when the order of proposed contributions is reversed.
        self.assertEqual(c.pack([system,observable],self.tmp/'other.zip')['sha256'],info['sha256'])
        self.assertEqual(c.registry(addition=bundle),grouped)
        parts=[]
        for path in (system,observable):
            target=self.tmp/(path.name+'.zip')
            c.pack(path,target,store=self.store)
            parts.append(target)
        self.assertEqual(c.registry(addition=parts),grouped)
        self.assertEqual(c.registry(addition=[parts[0],observable]),grouped)
        for action,paths in [('check',[observable,system]),('verify',parts),('verify',[bundle])]:
            out=json.loads(subprocess.check_output([*command,action,*[str(path) for path in paths]]))
            self.assertEqual(out['items'],len(grouped['items']))
            self.assertFalse(out['codeExecuted'])
        self.assertFalse((c.STORE/'system').exists())

    def test_batch_fails_closed_on_bad_member_or_duplicate(self):
        self.sample()
        system=self.store/'system'
        observable=self.store/'energy'
        target=self.tmp/'bundle.zip'
        with self.assertRaisesRegex(ValueError,'重复'):
            c.pack([system,observable,system],target)
        self.assertFalse(target.exists())
        (system/'reference/coords.json').write_text('wrong')
        with self.assertRaisesRegex(ValueError,'摘要'):
            c.pack([system,observable],target)
        self.assertFalse(target.exists())
        (system/'reference/coords.json').write_bytes(c.encode({'positions':[[0,0,0]]}))
        old=c.MAX_FILES
        c.MAX_FILES=2
        try:
            with self.assertRaisesRegex(ValueError,'整批'):
                c.registry(addition=[observable,system])
        finally:
            c.MAX_FILES=old
        self.assertFalse(target.exists())

    def test_multilanguage_cli_and_rollback(self):
        driver=self.tmp/'driver.c'
        solver=self.tmp/'solve.f90'
        driver.write_text('// C entry fixture')
        solver.write_text('! Fortran fixture')
        command=[sys.executable,'-B',str(ROOT/'tools/contributions.py'),'init','two-language',
                 '--source',str(driver),'--language','C99','--source',str(solver),
                 '--language','Fortran 2008','--author','new-user','--summary','Mixed solver',
                 '--title','Test binding','--out',str(self.tmp)]
        created=json.loads(subprocess.check_output(command))
        item=get(self.tmp,created['id'])
        self.assertEqual([f['language'] for f in item['source']],['C99','Fortran 2008'])
        self.assertEqual(item['details']['entry'],item['source'][0]['path'])
        self.assertEqual([f['sha256'] for f in item['source']],
                         [c.sha(driver.read_bytes()),c.sha(solver.read_bytes())])
        archive=self.tmp/'sources.zip'
        c.pack(self.tmp/'two-language',archive)
        submitted=next(v for v in c.registry(addition=archive)['items'] if v['id']==created['id'])
        self.assertEqual(len(submitted['source']),2)
        solver.write_bytes(b'bad\0file')
        with self.assertRaisesRegex(ValueError,'二进制'):
            c.initialize('no-binary',[driver,solver],['C','F90'],'tester','Bad','Test','Test only',
                         output=self.tmp)
        self.assertFalse((self.tmp/'no-binary').exists())

    def test_multisource_same_basename_and_shared_label(self):
        src=self.tmp/'draft'
        files=[src/folder/'entry.c' for folder in ('a','b')]
        for path in files:
            path.parent.mkdir(parents=True)
            path.write_text('// '+path.parent.name)
        args=['shared-name',files,'C99','guest','Test','Both kernels','Test']
        with self.assertRaisesRegex(ValueError,'重名'):
            c.initialize(*args,output=self.tmp)
        with self.assertRaisesRegex(ValueError,'语言'):
            c.initialize('bad-labels',files,['C99','Fortran','Python'],*args[3:],output=self.tmp)
        with self.assertRaisesRegex(ValueError,'根目录'):
            c.initialize(*args,output=self.tmp,source_root=src/'a')
        c.initialize(*args,output=self.tmp,source_root=src)
        item=get(self.tmp,'shared-name')
        self.assertEqual([f['language'] for f in item['source']],['C99','C99'])
        self.assertEqual([f['path'] for f in item['source']],
                         ['contributions/shared-name/src/'+folder+'/entry.c' for folder in ('a','b')])
        with self.assertRaisesRegex(ValueError,'存在'):
            c.initialize(*args,output=self.tmp,source_root=src)

    def test_malformed_archives(self):
        for i,name in enumerate(['../kernel','a/b/c','contributions/foo/../a','contributions/foo/.private']):
            archive=self.tmp/(str(i)+'.zip')
            with zipfile.ZipFile(archive,'w') as z:
                z.writestr(name,b'value')
            with self.assertRaises(ValueError):
                c.load_zip(archive)
        path=self.tmp/'invalid.json'
        for text in ['{"id":"x","id":"y"}','{"cost":NaN}','{"value":1e999}']:
            path.write_text(text)
            with self.assertRaises(ValueError):
                c.parse(path.read_bytes())

    def test_evidence_removed_or_transferred(self):
        self.use_repository()
        candidate=get(self.store,'schur-check')
        for key,value in [('evidence',None),('selector','b'),('task',{'id':'xas-window','sha256':'0'*64}),
                          ('implementation',c.ref(get(self.store,'blas-fsr'))),('admitted',True)]:
            save(self.store,dict(candidate,details=dict(candidate['details'],**{key:value})))
            with self.subTest(key),self.assertRaises(ValueError):
                c.registry(self.store)
        # Changing the implementation and recomputing a contributor hash cannot transfer a measurement.
        changed=get(self.store,'schur-fsr')
        changed['summary']='New program'
        save(self.store,changed)
        candidate['details']['implementation']=c.ref(changed)
        save(self.store,candidate)
        with self.assertRaisesRegex(ValueError,'旧批次'):
            c.registry(self.store)

    def sample(self):
        # Purely temporary scalar data test a different observable, architecture and programming language.
        inp=port('positions','Å','N × 3')
        energy=port('test-energy')
        density=port('density','1/Å³','grid')
        external=port('external','eV','grid')
        io=contract([inp],[energy])
        tags=dict(algorithm='solver',systems=['test-system'],observable='test-energy')
        open_tags=dict(tags,algorithm='*')
        coords=store_blob(self.store,'system','reference/coords.json',{'positions':[[0,0,0]]})
        save(self.store,source_item('system','system',contract([],[inp]),open_tags,
             dict(name='test-system',structure=coords)))
        save(self.store,source_item('energy','observable',io,open_tags,
             dict(name='test-energy',definition='Scalar synthetic test value')))
        def node(name,ins,outs,loop=None):
            return dict(id=name,title=name,inputs=ins,outputs=outs,iteration=loop)
        graph=[node('combine',[density,external],[energy]),
               node('density',[inp],[density],dict(limit=40,state='charge',stop='charge residual')),
               node('external',[inp],[external])]
        arch=source_item('nonfeff','architecture',io,open_tags,dict(graph=graph,method=None))
        arch_pin=save(self.store,arch)
        src=store_blob(self.store,'rust','src/lib.rs',b'// Rust fixture; never compiled')
        impl=source_item('rust','implementation',io,tags,
                         dict(architecture=arch_pin,bindings={},entry=src['path'],build='Cargo'))
        impl['source']=[dict(**src,language='Rust')]
        impl_pin=save(self.store,impl)
        hashes={'test-system':coords['sha256']}
        inputs=store_blob(self.store,'task','reference/test.json',
                          dict(inputs=hashes,targets={'test-system':[[2.],[4.]]}))
        task=source_item('task','task',io,open_tags,
                         dict(reference=inputs,evaluator='values/1',repeats=1,protocol='Scalar/1'))
        task_pin=save(self.store,task)
        def result(key,y,seconds,baseline,version):
            rows=[{'test-system':dict(values=[y],seconds=seconds,memoryMiB=12.)}]
            payload=dict(task=task_pin,implementation=impl_pin,
                         environment=dict(platform='fixture',hardware='test',threads=1,batch='same'),
                         inputs=hashes,trials=rows)
            evidence=store_blob(self.store,key,'evidence/run.json',payload)
            r=source_item(key,'result',io,tags,dict(task=task_pin,implementation=impl_pin,
                          selector=None,evidence=evidence,baseline=baseline))
            r.update(version=version,parents=[baseline] if baseline else [])
            return save(self.store,r)
        old=result('old',3.,1.,None,1)
        result('new',7.,2.,old,2)

    def test_arbitrary_graph_and_technical_regression(self):
        self.sample()
        data=c.registry(self.store)
        arch=next(i for i in data['items'] if i['kind']=='architecture')
        self.assertEqual(arch['order'],['density','external','combine'])
        self.assertEqual(c.match(data,'rust')['matches'][0]['task'],'task')
        self.assertEqual(c.match(data,'task')['matches'][0]['implementation'],'rust')
        recent=next(r for r in data['results'] if r['id']=='new')
        self.assertEqual(recent['metrics']['mae'],4.)
        self.assertEqual(recent['comparison']['delta']['mae'],3.)
        self.assertEqual(recent['comparison']['regressions'],['mae','seconds'])
        self.assertEqual(recent['timingStatus'],'reported')
        self.assertFalse(recent['scientific'])
        self.assertFalse(recent['application'])
        changed=deepcopy(recent)
        changed.update(id='other',environment='other-platform')
        self.assertEqual(set(c.compare_results(changed,recent)['delta']),{'mae'})
        current=get(self.store,'new')
        current['version']=1
        save(self.store,current)
        with self.assertRaisesRegex(ValueError,'父版本'):
            c.registry(self.store)

    def test_unsupported_domains_and_graph_failures(self):
        self.sample()
        good=get(self.store,'nonfeff')
        for mode in ('loop','axis','unused','iteration','rename'):
            bad=deepcopy(good)
            graph=bad['details']['graph']
            if mode=='loop':graph[1]['inputs']=graph[0]['outputs']
            if mode=='axis':graph[0]['inputs'][0]['unit']='Ha'
            if mode=='unused':graph[0]['inputs'].pop()
            if mode=='iteration':graph[1]['iteration']['limit']=0
            if mode=='rename':graph[1]['id']=graph[2]['id']
            with self.subTest(mode),self.assertRaises(ValueError):
                c.validate_graph(bad)
        task=get(self.store,'task')
        impl=get(self.store,'rust')
        for key,bad in [('algorithm','other'),('systems',['other']),('observable','other')]:
            incompatible=dict(task,tags=dict(task['tags'],**{key:bad}))
            self.assertIn(key,c.compatible(incompatible,impl))
        impl['contract']['conditions']['spin']='unrestricted'
        self.assertEqual(c.compatible(task,impl),['conditions'])

    def test_independent_reviews_cannot_self_approve(self):
        self.sample()
        subject=get(self.store,'new')
        evidence=store_blob(self.store,'review','evidence/reproduction.json',dict(check='local only'))
        commit='https://github.com/example/independent/commit/'+'1'*40
        d=dict(result=c.ref(subject),role='reproduction',verdict='support',rationale='test check',
               evidence=evidence,attestation=commit)
        item=source_item('review','review',subject['contract'],subject['tags'],d)
        item['roles']={'outside':['reviewer']}
        save(self.store,item)
        with self.assertRaisesRegex(ValueError,'自审'):
            c.registry(self.store)
        item.update(author='another',roles={'another':['reviewer']})
        save(self.store,item)
        self.assertFalse(c.registry(self.store)['reviews'][0]['authenticated'])
        verified={c.digest(item):dict(reviewer='another',role='reproduction',
                                      commit=commit,subject=c.digest(subject))}
        data=c.registry(self.store,verified=verified)
        self.assertTrue(data['reviews'][0]['authenticated'])
        result=next(r for r in data['results'] if r['id']=='new')
        self.assertNotIn('reproduction',result['missingReviews'])
        self.assertIn('experiment',result['missingReviews'])
        self.assertFalse(result['scientific'])
        self.assertFalse(result['application'])

    def test_untrusted_times_or_incomplete_predictions(self):
        self.sample()
        path=self.store/'new/evidence/run.json'
        original=c.parse(path.read_bytes())
        for update in [dict(seconds=-1),dict(seconds=True),dict(memoryMiB=None),
                       dict(values=[1,2]),dict(values=[]),dict(values=[False])]:
            evidence=deepcopy(original)
            evidence['trials'][0]['test-system'].update(update)
            item=get(self.store,'new')
            item['details']['evidence']=store_blob(self.store,'new','evidence/run.json',evidence)
            save(self.store,item)
            with self.subTest(update),self.assertRaises(ValueError):
                c.registry(self.store)


if __name__=='__main__':
    unittest.main()
