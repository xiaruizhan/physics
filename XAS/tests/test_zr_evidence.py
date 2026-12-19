from copy import deepcopy
import unittest
from experiments.verify import saved
from experiments.zr_evidence import verify


class ZirconiumArchiveTest(unittest.TestCase):
    def test_both_stages_required(self):
        prior=saved('zr-prediction')
        result=saved('zr-reveal')
        verify(prior,result)
        for edit in ('count','proof','prediction','unphysical','rewrite','window'):
            trial=deepcopy(result)
            if edit=='count':
                trial['windows']['far_edge']['rows']-=1
            elif edit=='proof':
                trial['packet_sha256']='1'*64
            elif edit=='prediction':
                trial['stage']='prediction'
            elif edit=='unphysical':
                trial['windows']['near_edge']['mean_absolute_relative_error']=.01
            elif edit=='rewrite':
                trial['physics']['delta_scf_eV']+=.5
            else:
                trial['windows'].pop('far_edge')
            with self.subTest(edit=edit), self.assertRaises(ValueError):
                verify(prior,trial)
        prior['packet_sha256']=result['packet_sha256']='2'*64
        with self.assertRaises(ValueError):
            verify(prior,result)
