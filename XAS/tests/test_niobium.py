import unittest
import numpy as np
from experiments.niobium import nb_transmission, predict, select


class FoilPredictionTests(unittest.TestCase):
    def test_opacity_units(self):
        self.assertAlmostEqual(nb_transmission([0.])[0],1.)
        self.assertAlmostEqual(nb_transmission([.01])[0],
                               np.exp(-.01e-18*6.02214076e23*8.570*.00127/92.90637))
        for bad in ([-1.],[np.nan],[np.inf],[],[[3.]]):
            with self.assertRaises(ValueError):
                nb_transmission(bad)

    def test_only_upstream_channels_accepted(self):
        blank=([1.,2.,3.],[10.,5.,4.],[5.,2.5,2.])
        y=predict(blank, [1.5,2.5],[20.,22.],[0.,0.])
        np.testing.assert_allclose(y,[10.,11.])
        with self.assertRaises(ValueError):
            predict(blank,[3.5],[20.],[.01])
        with self.assertRaises(ValueError):
            predict(blank,[1.5],[20.],[-.1])

    def test_exact_windows(self):
        x=np.array([18935.59,18935.6,19085.59,19085.6,19999.,20001.,20001.1])
        a=select(x)
        np.testing.assert_array_equal(x[a['near_edge']],[18935.6,19085.59])
        np.testing.assert_array_equal(x[a['anchor_window']],[19999.,20001.])
