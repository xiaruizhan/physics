import unittest
import numpy as np
from experiments import pf_diagnostics as d
from experiments import verify


class TestPFDiagnostics(unittest.TestCase):
    def test_contrast_decomposition(self):
        e=np.array([18945.,19010.])
        x=d.components(e,np.array([1.,2.]),np.array([3.,1.]),
                       np.array([.8,.9]),np.array([.7,.25]))
        self.assertAlmostEqual(x['total'], np.log(.9/.25)-np.log(.8/.7))
        self.assertAlmostEqual(x['observed_attenuation'], np.log(.7/.25)+np.log(2.))
        self.assertAlmostEqual(x['transfer_ratio'], np.log(1./3.))

    def test_archive_boundaries(self):
        report=verify.saved('pf-comparison')
        score=verify.saved('pf-reveal')
        prior=verify.saved('paths')
        d.verify(report,score,prior)
        report['contributions']['transfer_ratio']=0.
        with self.assertRaises(ValueError):
            d.verify(report,score,prior)
