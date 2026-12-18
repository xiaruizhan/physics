import copy
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'tools'))
from build import compile_data, check_arch, measure, frontier


class Scoring(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data=compile_data()

    def test_frontiers(self):
        data=self.data['models']
        for s,ids in [('all',['M03','M05','M07']),('FeO',['M03','M05','M07']),('Pd',['M06','M08'])]:
            self.assertEqual([m['id'] for m in data if m['stats'][s]['front']],ids)
        for key, err, sec in [('M03',.455775,8.558),('M05',.446599,8.809),('M07',.437189,46.318)]:
            item = next(m for m in data if m['id']==key)['stats']['all']
            self.assertEqual(round(item['error'],6),err)
            self.assertEqual(round(item['seconds'],3),sec)

    def test_ties(self):
        rows=[dict(error=y,seconds=x) for x,y in [(1,.2),(1,.2),(1,.4),(2,.2),(2,.1)]]
        frontier(rows)
        self.assertEqual([r['front'] for r in rows],[True,True,False,False,True])

    def test_undeclared_feedback_and_wrong_port(self):
        for mutation in ['cycle','comp','loop','unrelated']:
            a=copy.deepcopy(self.data['architectures']['A01'])
            if mutation=='cycle':a['stages'][0]['inputs']=['phases']
            if mutation=='comp':a['stages'][0]['options']=['blas']
            if mutation=='loop':a['feedback']=[dict(stage='not-a-stage',state='x',stop='stop')]
            if mutation=='unrelated':a['stages'][-1]['inputs']=['sites']
            with self.assertRaises(ValueError):check_arch(a,self.data['components'],self.data['tasks'])

    def test_bad_submissions(self):
        for case in ['nan','missing','short','mixed','stage','clock','trial','window','implementation']:
            item=copy.deepcopy(self.data['models'][0])
            m=item['systems']['FeO']
            if case=='nan':m['mu'][0]=float('nan')
            if case=='missing':del item['systems']['Pd']
            if case=='short':m['mu'].pop()
            if case=='mixed':item['machine']='different'
            if case=='stage':del m['trials'][0]['stages']['fms']
            if case=='clock':m['trials'][0]['wall']=0
            if case=='trial':m['trials'].pop()
            if case=='window':m['mu'][20]*=2
            if case=='implementation':item['components']['hole']='blas'
            with self.assertRaises(ValueError,msg=case):
                measure(item,self.data['architectures'][item['architecture']],self.data['reference'],True)


if __name__=='__main__':unittest.main()
