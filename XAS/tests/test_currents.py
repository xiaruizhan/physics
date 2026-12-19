import unittest
import numpy as np
from src.currents import Calibration, evaluate, predict_it


class RawTests(unittest.TestCase):
    def setUp(self):
        self.x = np.linspace(7080,7184,53)
        self.it = np.linspace(10,11,53)
        self.ratio = .3-.001*(self.x-7100)
        self.cal = Calibration.fit('upstream',self.x,self.it,self.it*self.ratio)

    def test_air_dark_and_gain(self):
        # Absolute expected electrical readings with independent background.
        y = predict_it([11.,21.],[0.,np.log(2)],gain=.5,incident_dark=1.,transmitted_dark=4.)
        np.testing.assert_allclose(y,[9.,9.])
        with self.assertRaises(ValueError):
            predict_it([1.],[.3],gain=.5,incident_dark=1.,transmitted_dark=0.)

    def test_interpolation_independent_of_target(self):
        out = self.cal.predict('held',self.x[1:-1]+.5,self.it[1:-1]*3)
        np.testing.assert_allclose(out,(self.ratio[1:-1]-.0005)*self.it[1:-1]*3)
        self.assertLess(evaluate(out,out)['relative_l1'],1e-14)
        self.assertAlmostEqual(evaluate(out,2*out)['relative_l1'],.5)
        self.assertAlmostEqual(evaluate(out,2*out)['log_mae'],np.log(2))

    def test_cannot_score_calibration_itself(self):
        with self.assertRaises(ValueError):
            self.cal.predict('upstream',self.x,self.it)

    def test_missing_points_units_and_nonpositive(self):
        for x, it in [(self.x+5,self.it),(self.x,self.it*0),(self.x[::-1],self.it),
                      (self.x,self.it*float('nan'))]:
            with self.assertRaises(ValueError):
                self.cal.predict('other',x,it)
        with self.assertRaises(ValueError):
            evaluate(self.it,self.it[:-1])
