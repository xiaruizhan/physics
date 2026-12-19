import unittest
from src.gate import performance, identify


def case():
    return dict(sample='sample', resource='cpu-1', protocol='absolute', extent='structure-to-detector',
                common_operator='transmission-1', grid='native', variant='independent', cold=True,
                full_cost=True, quality=True, truth='independent', held_out=True,
                detector='It', adjusted_on_target=False, verified=True, time_s=[.1]*10)


class TestGate(unittest.TestCase):
    def test_both_references_required(self):
        r = case()
        a = dict(r,variant='FEFF',time_s=[10.]*10)
        b = dict(r,variant='FDMNES',time_s=[11.]*10)
        self.assertTrue(performance(r,[a,b])['criterion_met'])
        self.assertIsNone(performance(r,[a])['minimum_ratio'])
        b['time_s'][-1]=9.9
        self.assertFalse(performance(r,[a,b])['criterion_met'])
        self.assertEqual(performance(r,[a,b])['minimum_ratio'],99)
        for key,value in [('truth','selected-by-simulation'), ('quality',False), ('detector','Ir'),
                          ('extent','kernel'), ('adjusted_on_target',True),('resource','gpu'),
                          ('time_s',[0.]*10), ('time_s',[float('nan')]*10),('verified',False)]:
            self.assertIsNone(performance(dict(r,**{key:value}),[a,b])['minimum_ratio'])

    def test_open_set(self):
        vals = dict(a=[1.,1.01,.98],b=[1.,2.,1.])
        self.assertEqual(identify([1.]*3,vals,[.02]*3)['state'],'single-compatible')
        self.assertEqual(identify([1.]*3,vals,[1.]*3)['state'],'ambiguous')
        self.assertEqual(identify([0.]*3,vals,[.02]*3)['state'],'outside-set')
        self.assertIsNone(identify([1.]*3,vals,[.02]*3)['truth'])
        with self.assertRaises(ValueError):
            identify([1.]*3,dict(a=[1.],b=[1.]*3),[.02]*3)
