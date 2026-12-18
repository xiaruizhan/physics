"""Research admission, negative controls, numerical invariants and failure cases."""
from copy import deepcopy
import ctypes
from pathlib import Path
import subprocess,sys,tempfile,unittest,os

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'tools'))
from ofp import registry,read,ROOT,execute,order,validate,digest,seal
from build import compile_data
import numpy as np

class Research(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.d=registry()
        cls.p=cls.d['plans']['window-control']
        cls.people=cls.d['people']
        cls.data=compile_data()

    def test_public_replay(self):
        r=execute(self.p,self.data,self.people)
        t=r['output']['tables'][0]['rows']
        self.assertEqual(t[0][3],.071667)
        self.assertTrue(all(x[-1]==0 for x in t[1:]))
        self.assertEqual(r['agent'],'human')
        self.assertEqual(r['output'],next(z['output'] for z in self.d['records'].values() if z['plan']==self.p['id']))

    def test_semantic_contract(self):
        for key,val in [('budget',0),('access','local'),('author','absent'),('id','../abc')]:
            with self.assertRaises(ValueError):order(dict(self.p,**{key:val}),self.people)
        for i,inputs in [(2,['predictions','reference']),(1,['validation']),(0,['absent']),(4,['runtime'])]:
            p=deepcopy(self.p)
            p['nodes'][i]['inputs']=inputs
            with self.assertRaises(ValueError):order(p,self.people)
        with self.assertRaises(ValueError):execute(self.d['plans']['atlas-residuals'],self.data,self.people)

    def test_bad_records(self):
        for key,val in [('status','independent'),('agent',''),('proof','0'*64),('author','abc')]:
            r=execute(self.p,self.data,self.people)
            r[key]=val
            with self.assertRaises(ValueError):validate(r,self.p,self.people)
        for reason in ['time','private','modified']:
            r=execute(self.p,self.data,self.people)
            if reason=='time':r['steps'][0]['seconds']=1000
            elif reason=='private':
                r['output']['finding']='file://example'
                r['steps'][-1]['hash']=digest(r['output'])
            else:r['output']['tables'][0]['rows'][1][3]=0
            r['proof']=seal(r)
            r['id']=r['plan']+'-'+r['proof'][:10]
            with self.assertRaises(ValueError):validate(r,self.p,self.people)

    def test_measurement_partitions(self):
        o=next(t['output'] for t in self.d['records'].values() if t['plan']=='atlas-residuals')
        self.assertEqual([row[1] for row in o['tables'][0]['rows']],[752,176,183])
        self.assertEqual(o['tables'][1]['rows'],[[0,0,0]])
        for p in o['profiles']:
            self.assertEqual(np.shape(p['lines']),(3,133))
            self.assertTrue(np.all(np.diff(p['lines'],axis=0)>=0))
        self.assertEqual(o['profiles'][0]['count'],sum(t['count'] for t in o['profiles'][1:]))

class Engine(unittest.TestCase):
    def test_resolvent(self):
        import real_space as rs
        with tempfile.TemporaryDirectory() as folder:
            kernel=rs.compile_kernel(Path(folder))
            self.assertLess(rs.test(kernel),1e-10)
            v=np.zeros(8)
            a,b=rs.project(kernel,2,1.,v,np.ones(8),12)
            self.assertAlmostEqual(a[0],1.5)
            self.assertEqual(len(a),1)
            with self.assertRaises(ValueError):rs.project(kernel,2,1.,v,v,12)
            with self.assertRaises(ValueError):rs.project(kernel,2,1.,v,v[:7],12)

    def test_iterations(self):
        with tempfile.TemporaryDirectory() as path:
            dest=Path(path)/'mix.so'
            subprocess.run(['c++','-std=c++17','-fPIC','-dynamiclib' if sys.platform=='darwin' else '-shared',
                            ROOT/'engine/mixing.cpp','-o',dest],check=True)
            f=ctypes.CDLL(str(dest)).ofp_mix_
            f.restype=None
            i,d=ctypes.c_int,ctypes.c_double
            wt=(d*251)(1.,2.);x=(d*251)(1.,2.);res=(d*251)(.5,-1.);out=(d*251)()
            info=i();norm=d()
            for k in [1,2,1]:
                args=[i(k),d(.25),i(0),i(2),wt,x,res,out,info,norm]
                f(*(ctypes.byref(arg) for arg in args))
                self.assertEqual(info.value,k-1)
                self.assertAlmostEqual(norm.value,np.sqrt(1.25))
                self.assertAlmostEqual(out[0],1.125)
                self.assertAlmostEqual(out[1],1.875)
class FinalAudit(unittest.TestCase):
    def test_parity(self):
        import octant,real_space
        with tempfile.TemporaryDirectory() as path:
            self.assertLess(octant.small_test(real_space.compile_kernel(Path(path))),1e-10)
        with self.assertRaisesRegex(ValueError,'broken reflection'):
            octant.restrict(4,.25,np.arange(64.),np.zeros((3,64)))
        with self.assertRaisesRegex(ValueError,'wrong parity'):
            octant.restrict(4,.25,np.zeros(64),np.ones((3,64)))

    def test_project(self):
        from project_check import inspect
        data=compile_data()
        p=dict(format='ofp-xas-project-1',edge=7112,material='FeO',model='M01',baseline=False,exp=None,pred=None,scan='mean')
        r=inspect(p,data)
        self.assertEqual(r['source'],'frozen')
        self.assertEqual(r['status'],'personal')
        exp=[[7112+i,1.] for i in range(45)]
        clean=inspect(dict(p,exp=exp,pred=exp,notes='PRIVATE_DATA'),data)
        self.assertEqual(clean['mae'],0)
        self.assertNotIn('PRIVATE_DATA',str(clean))
        for q in [dict(p,scan='wrong'),dict(p,exp=exp[:-10]),dict(p,pred=exp[::-1]),dict(p,edge=7113)]:
            with self.assertRaises(ValueError):inspect(q,data)

    def test_registry_baselines(self):
        from build import add_baselines
        data=compile_data()
        refs=add_baselines(data)
        self.assertEqual(set(refs),{t['id'] for t in data['catalog']['methods']})
        self.assertEqual(refs['feff']['model'],'M01')
        self.assertEqual([len(refs[k]['pairs']) for k in ['exciting','ocean','xspectra']],[2,2,2])
        data['models'][0]['sha256']='0'*64
        with self.assertRaises(ValueError):add_baselines(data)

    def test_no_self_review(self):
        from ofp import approvals,dump
        data=registry()
        r=next(iter(data['records'].values()))
        item=dict(id='review',reviewer=r['author'],record=r['id'],proof=r['proof'],evidence='https://github.com/example/review/commit/'+'a'*40,artifact='1'*64,
                  decision='accept',checks=dict(replay=True,physics=True,experiment=True,performance=True,independence=True))
        with tempfile.TemporaryDirectory() as path:
            base=Path(path)
            (base/'reviews').mkdir()
            f=base/'reviews/review.json'
            f.write_text(dump(item))
            with self.assertRaises(ValueError):approvals(base,data['people'],data['records'])
            item['reviewer']='external'
            people=dict(data['people'],external={})
            item['checks']['physics']=False
            f.write_text(dump(item))
            with self.assertRaises(ValueError):approvals(base,people,data['records'])
            item['checks']['physics']=True
            f.write_text(dump(item))
            self.assertEqual(len(approvals(base,people,data['records'])),1)

    def test_ranking_ties(self):
        from retrieval import rank
        q=np.array([1.,.9])
        self.assertEqual(rank(q,np.stack([q,q]),0),(0,1))
        self.assertEqual(rank(q,np.stack([q,q+.3]),0),(1,0))

    def test_public_quarantine(self):
        d=registry()
        self.assertIsInstance(d['reviews'],dict)
        o=next(t['output'] for t in d['records'].values() if t['plan']=='facility-repeat')
        self.assertEqual(sum(o['tables'][1]['rows'][0]),752)
        self.assertEqual(len(o['tables'][2]['rows']),8)
        for item in d['records'].values():
            self.assertNotIn('sample_id',str(item))
            self.assertNotIn('record_dir',str(item))
            self.assertEqual(item['status'],'unreviewed')
