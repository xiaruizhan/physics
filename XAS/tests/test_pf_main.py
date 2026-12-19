"""PF main beam, synthetic tests only. No experimental data are opened here."""
import copy
import json
import unittest
from unittest.mock import patch
import numpy as np
from experiments import pf_inputs as source
from experiments import pf_main as p


def fixture():
    x = np.array([18900.,18935.6,18945.,18945.,18974.,18980.,18990.,19010.,19020.,19085.6])
    return source.Inputs(np.array([18800.,18945.,18945.,19100.]),
                         np.array([2.,1.,3.,4.]), np.array([1.,1.,1.,2.]),
                         x, 10.*np.ones_like(x))


def model(x):
    # Zr optical depth ln 2, Nb ln 5. Common throughput 1, so R=1/2.
    return {el:np.full_like(x, np.log(k)) for el,k in [('Zr',2.),('Nb',5.)]}, {
        'Nb':{'delta_scf_eV':18974.94}, 'Zr':{'delta_scf_eV':17990.58}}


class TestMain(unittest.TestCase):
    def test_physical_units(self):
        self.assertAlmostEqual(p.depth('Nb', .01),6.02214076e23*8.570*18.e-4/92.90637*1.e-20)
        self.assertEqual(p.depth('Zr',0.),0.)
        for v in (np.nan,np.inf,-.1):
            with self.assertRaises(ValueError):
                p.depth('Zr',v)

    def test_reference_not_a_blank_and_repeats(self):
        d=fixture()
        rows=p.grid(d)
        np.testing.assert_array_equal(rows,[1,2,3,4,5,6,7,8])
        x=d.nb_energy[rows]
        np.testing.assert_array_equal(p.ratio(d,x),np.full(x.shape,.5))
        values,baseline=p.transfer(d,rows,model(x)[0])
        np.testing.assert_allclose(values,2.)
        np.testing.assert_allclose(baseline,5.)
        self.assertEqual(values.size,8)

    def test_no_extrapolation_or_axis_substitution(self):
        d=fixture()
        for b in [d._replace(zr_energy=d.zr_energy+200),
                  d._replace(nb_energy=d.nb_energy[::-1]),
                  d._replace(zr_i1=-d.zr_i1),
                  d._replace(nb_i0=d.nb_i0[:-1])]:
            with self.assertRaises(ValueError):
                p.grid(b)
        with self.assertRaises(ValueError):
            p.ratio(d,np.array([18795.,18900.]))

    def test_constant_gain_cancels_only_in_contrast(self):
        x=fixture().nb_energy
        err=np.where(x>18985.6,.1,-.02)
        self.assertAlmostEqual(p.contrast(x,err),.12)
        self.assertAlmostEqual(p.contrast(x,err+3.),.12)
        with self.assertRaises(ValueError):
            p.contrast(x[:4],err[:4])

    def test_no_target_before_commitment(self):
        d=fixture()
        with patch.object(source,'load_inputs',return_value=d) as read, \
             patch.object(source,'open_target',return_value=np.full_like(d.nb_i0,2.)) as opener, \
             patch.object(p,'compute_depths',side_effect=model) as solve:
            packet,summary=p.predict(None)
            digest=summary['packet_sha256']
            self.assertEqual(solve.call_count,1)
            self.assertNotIn('predicted_I1',json.dumps(summary))
            self.assertEqual(opener.call_count,0)
            with self.assertRaises(ValueError):
                p.reveal(None,packet,expected_sha256='0'*64)
            for k in ('row_index','energy_eV','predicted_I1','no_contrast_I1'):
                bad=copy.deepcopy(packet)
                bad['prediction'][k][0]+=1
                with self.assertRaises(ValueError):
                    p.reveal(None,bad,expected_sha256=digest)
            read.return_value=d._replace(nb_i0=d.nb_i0+1)
            with self.assertRaises(ValueError):
                p.reveal(None,packet,expected_sha256=digest)
            opener.assert_not_called()
            read.return_value=d
            out=p.reveal(None,packet,expected_sha256=digest)
            opener.assert_called_once()
            self.assertEqual(solve.call_count,1)
            self.assertAlmostEqual(out['scores']['near_edge']['mare'],0.)
            self.assertAlmostEqual(out['control']['mare'],1.5)
            self.assertEqual(out['scores']['gap']['rows'],1)
            self.assertIsNone(out['admission'])
            self.assertNotIn('observed_I1',json.dumps(out))

    def test_reject_nonfinite_or_invalid_target(self):
        d=fixture()
        with patch.object(source,'load_inputs',return_value=d),patch.object(p,'compute_depths',side_effect=model):
            packet,summary=p.predict(None)
            for val in (np.nan,0.,-2.):
                with patch.object(source,'open_target',return_value=np.full_like(d.nb_i0,val)):
                    with self.assertRaises(ValueError):
                        p.reveal(None,packet,expected_sha256=summary['packet_sha256'])
