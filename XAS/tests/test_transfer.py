import copy
import json
from pathlib import Path
import unittest
from experiments import candidates_check
from experiments.transfer import check_panel, panel
import numpy as np


class TransferTest(unittest.TestCase):
    def test_reject_altered_scores(self):
        d=json.loads((Path(__file__).parents[1]/'results/candidates.json').read_text())
        candidates_check.verify(d)
        key=next(iter(d['rows']))
        for field, value in [('assignment','TiO2'),('omissions',[[]]*6),('margin',1.),('first',['mp-wrong'])]:
            changed=copy.deepcopy(d)
            changed['rows'][key][field]=value
            with self.assertRaises(ValueError):
                candidates_check.verify(changed)

    def test_excluded_phase_never_labeled(self):
        x=np.arange(4975.,5008.,0.2)
        q={'u':('Rutile',x,np.sin(x)),'v':('Brookite',x,np.cos(x))}
        b={'a':('Rutile',x,np.sin(x)),'b':('Anatase',x,np.cos(x))}
        out=panel(q,b)
        check_panel(out)
        self.assertEqual(out['matches'],1)
        self.assertEqual(out['eligible'],1)
        self.assertEqual(out['queries']['v']['first'],['b'])
        self.assertIsNone(out['queries']['v']['assignment'])
        out['queries']['v']['matched']=True
        with self.assertRaises(ValueError):
            check_panel(out)

    def test_overlap(self):
        x=np.arange(4975.,5008.,0.2)
        b={'a':('Rutile',x,np.sin(x)),'b':('Anatase',x,np.cos(x))}
        with self.assertRaises(ValueError):
            panel(b,b)
