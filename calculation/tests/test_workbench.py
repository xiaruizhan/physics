"""Scientific checks with no FEFF dependency. The optional numerical tests use NumPy and Gemmi."""
from importlib.util import find_spec
from pathlib import Path
import tempfile
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'tools'))
from build import compile_data
from workbench import Jobs, deck, combine_sites, make_cluster


class Library(unittest.TestCase):
    def test_coverage(self):
        data = compile_data()
        d = data['catalog']
        labels = set(tuple(s) for s in d['systems'])
        self.assertEqual(len(labels), len(d['systems']))
        self.assertGreaterEqual(len(labels), 286)
        self.assertTrue({('FeO', 'Fe'), ('Pd', 'Pd')} <= labels)
        self.assertEqual(set(d['observables']), {k for m in d['methods'] for k in m['targets']})
        ids = {m['id'] for m in d['methods']}
        self.assertTrue({'ocean','xspectra','exciting','feff'} <= ids)
        self.assertEqual(len(d['ti']['samples']),13)
        self.assertEqual(len(set(r[0].split(':')[0] for r in d['ti']['samples'])),10)
        self.assertEqual(len(d['ti']['pairs']),3)
        self.assertEqual(len(data['models']),8)
        for item in data['models']:
            lines = deck(['TITLE study','SCF placeholder','END'], item).splitlines()
            self.assertEqual(sum(x.startswith('SCF ') for x in lines),int(item['components']['potential']=='scf'))
            self.assertEqual(sum(x.startswith('COREHOLE ') for x in lines),1)

    def test_inputs(self):
        with tempfile.TemporaryDirectory() as base:
            jobs=Jobs(base)
            self.assertEqual(jobs.request('history',{}),[])
            self.assertEqual(jobs.records(),[])
            with self.assertRaisesRegex(ValueError,'边位'):
                jobs.request('start',dict(name='Standard',model='M05',material='FeO',edge=7113))
            with self.assertRaisesRegex(ValueError,'未找到'):
                jobs.request('job',dict(id='0'*20))
            jobs.executor.shutdown()

    @unittest.skipUnless(find_spec('numpy'),'numerical workbench needs NumPy')
    def test_weights_and_support(self):
        import numpy as np
        a = np.array([[10,1],[35,2],[60,3]],float)
        b = np.array([[15,4],[40,4],[55,4]],float)
        out = combine_sites([(a,2,.5),(b,1,2)],10)
        np.testing.assert_allclose(out[:,0],[15,35,40,55])
        np.testing.assert_allclose(out[:,1],(np.array([1.2,2,2.2,2.8])+8)/3)
        with self.assertRaisesRegex(ValueError,'共同能区'):
            combine_sites([(a,1,1),(b,1,1)],20)

    @unittest.skipUnless(find_spec('gemmi'),'structure import needs Gemmi')
    def test_crystal(self):
        raw="""data_unit
_cell_length_a 2.86
_cell_length_b 2.86
_cell_length_c 2.86
_cell_angle_alpha 90
_cell_angle_beta 90
_cell_angle_gamma 90
_symmetry_space_group_name_H-M 'I m -3 m'
loop_
_atom_site_label
_atom_site_type_symbol
_atom_site_fract_x
_atom_site_fract_y
_atom_site_fract_z
_atom_site_occupancy
Fe0 Fe 0 0 0 1
"""
        crystal=make_cluster(raw,0)
        self.assertEqual(crystal['sites'][0]['count'],2)
        self.assertAlmostEqual(crystal['first'], 2.86*3**.5/2)
        with self.assertRaisesRegex(ValueError,'全占位'):
            make_cluster(raw.rstrip()[:-1]+'0.5\n',0)
        with self.assertRaisesRegex(ValueError,'位点无效'):
            make_cluster(raw,1)
