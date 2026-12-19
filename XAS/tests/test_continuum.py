import unittest
import numpy as np
from src.continuum import continuum, stobbe, cross_section, sum_rule


class CoulombTests(unittest.TestCase):
    def test_threshold_limit(self):
        density = 256/3*np.exp(-4)
        self.assertAlmostEqual(stobbe([0])[0],density,places=12)
        self.assertAlmostEqual(continuum([0])[0],density,places=7)
        self.assertTrue(6.30 < cross_section(density) < 6.31)

    def test_independent_pointwise_oracle(self):
        k = np.array([0., 1e-8,.01,.2,1.,2.,4.])
        np.testing.assert_allclose(continuum(k), stobbe(k), rtol=1e-6, atol=1e-12)

    def test_quadrature_has_both_sectors(self):
        bound, free = sum_rule()
        self.assertTrue(.56 < bound < .57 and .43 < free < .44)
        self.assertAlmostEqual(bound + free,1,places=8)

    def test_grid_refines(self):
        k = np.linspace(0,3,51)
        errors = [np.max(abs(continuum(k,steps=n)/stobbe(k)-1)) for n in (400,800,1600)]
        self.assertTrue(errors[0]>8*errors[1] and errors[1]>8*errors[2])

    def test_out_of_domain(self):
        for k in ([], [-.1],[np.nan],[[.3]]):
            with self.assertRaises(ValueError):
                continuum(k)
        with self.assertRaises(ValueError):
            continuum([25.],steps=150)
