import unittest
from unittest.mock import patch
from experiments import pf_evidence as proof, verify


class TestEvidence(unittest.TestCase):
    def test_locked_evidence(self):
        a,b = verify.saved("pf-prediction"), verify.saved("pf-reveal")
        proof.verify(a,b)
        for field, value in (("verified_response", True),("target", 3640),
                             ("admission", True),("packet_sha256","")):
            with self.assertRaises(ValueError):
                proof.verify(dict(a,**{field:value}), b)
        for field, value in (("log_step", 0.), ("rows",427),("better_than_control",False)):
            with self.assertRaises(ValueError):
                proof.verify(a,dict(b,**{field:value}))

    def test_inconsistent_subgroups(self):
        r=verify.saved("pf-reveal")
        for key in ("rows","mare","bias","mean_abs_log_error"):
            v=r["scores"]["gap"][key]
            r["scores"]["gap"][key]=0
            with self.assertRaises(ValueError):
                proof.check_scores(r)
            r["scores"]["gap"][key]=v

    def test_replay_stops_on_wrong_packet_before_access(self):
        with patch("pathlib.Path.read_bytes",return_value=b"{}"),patch.object(proof.pf,"reveal") as open_it:
            with self.assertRaises(ValueError):
                proof.replay(None,"invalid")
            open_it.assert_not_called()
