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
