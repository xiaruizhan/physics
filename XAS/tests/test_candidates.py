import unittest
import numpy as np
from src.candidates import fingerprint, compare, signal, archive_identity, linked_record


class CandidateTests(unittest.TestCase):
    def setUp(self):
        self.x = np.linspace(4976.4, 5006.4, 121)
        self.y = 3 + np.cos((self.x-4981)**2/80)

    def test_detector_mapping(self):
        i0 = np.linspace(30, 50, self.x.size)
        np.testing.assert_allclose(signal('transmission', i0, i0*np.exp(-self.y)), self.y)
        np.testing.assert_allclose(signal('fluorescence', i0, i0*self.y), self.y)
        for bad in [i0*0, i0*np.nan, -i0]:
            with self.assertRaises(ValueError):
                signal('transmission', i0, bad)
        with self.assertRaises(ValueError):
            signal('mu', i0, i0)

    def test_projection_and_block_removal(self):
        candidates = {'a':(self.x, -self.y), 'b':(self.x, self.y)}
        result = compare(self.x, 3*self.y+4+self.x*0.05, candidates)
        self.assertEqual(result['first'], ['b'])
        self.assertAlmostEqual(result['cosine']['b'], 1)
        self.assertAlmostEqual(result['cosine']['a'], -1)
        self.assertEqual(result['omissions'], [['b']]*6)
        self.assertIsNone(result['assignment'])

    def test_exact_duplicates_tie(self):
        data = (self.x, self.y)
        self.assertEqual(fingerprint(*data), fingerprint(*[a.copy() for a in data]))
        self.assertNotEqual(fingerprint(self.x+.02, self.y), fingerprint(*data))
        result = compare(*data, {'a':data,'b':data})
        self.assertEqual(result['first'], ['a','b'])
        self.assertEqual(result['margin'], 0.)
        self.assertIsNone(result['assignment'])

    def test_fail_closed(self):
        x, y = self.x, self.y
        for tx, ty in [(x[1:],y[1:]), (x[::-1],y), (x,np.ones_like(y)),
                       (x,y[:-1]), (x,x*.1+1), (x,y*np.nan)]:
            with self.subTest(tx=tx[0]):
                with self.assertRaises(ValueError):
                    compare(x, y, {'a':(tx,ty),'b':(x,y)})
        with self.assertRaises(ValueError):
            compare(x[:20], y[:20], {'a':(x,y),'b':(x,y)})
        with self.assertRaises(ValueError):
            compare(x,y,{'a':(x,y)})

    def test_link_identity_and_equal_curves(self):
        rec={'absorber':'V','edge':'K','candidates':['mp-a','mp-b']}
        def doc(i):
            return {'spectrum_id':'source-EXAFS-V-K','spectrum_type':'EXAFS',
                    'material_id':'mp-'+i, 'absorbing_element':'V','edge':'K',
                    'energy':self.x,'intensity':self.y}
        key='candidate:source-EXAFS-V-K'
        links=[(key,doc(i)) for i in 'ab']
        result=linked_record(rec,links)
        self.assertEqual(result['distinct'],1)
        self.assertEqual(result['collisions'],[['mp-a','mp-b']])
        with self.assertRaises(ValueError):
            linked_record(rec,[(key,doc('c'))])

    def test_archive_identity(self):
        d=dict(task_id='abc',absorbing_element='Ti',spectrum_type='XANES',edge='K',
               spectrum_id='abc-XANES-Ti-K')
        d['spectrum']={k:d[k] for k in ['spectrum_type','absorbing_element','edge']}
        archive_identity(d,('abc','Ti','K'))
        for field in ['edge','task_id','absorbing_element','spectrum_id','spectrum_type']:
            with self.assertRaises(ValueError):
                archive_identity(dict(d,**{field:'wrong'}),('abc','Ti','K'))
        d['spectrum']['edge']='L3'
        with self.assertRaises(ValueError):
            archive_identity(d,('abc','Ti','K'))
