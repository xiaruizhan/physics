import unittest
import numpy as np
from src.measurement import optical_depth


class ObservationTests(unittest.TestCase):
    def test_line_and_optically_thick(self):
        d=optical_depth([.1, 2., 1300.],np.eye(3),[1.,1.,1.],[2.],[1.])
        np.testing.assert_allclose(d,[.2,4.,2600.])

    def test_average_before_log(self):
        got=optical_depth([0.,1.], [[.5,.5]], [1.,1.], [0., 2.], [.25,.75])
        self.assertAlmostEqual(got[0],-np.log(.625+.375*np.exp(-2.)))
        self.assertLess(got[0],.75)

    def test_scale_and_jensen(self):
        s=[.2,1.8]
        a=optical_depth(s,[[1.,2.]],[80.,40.],[1.],[1.])
        b=optical_depth(s,[[2.,4.]],[2.,1.],[1.],[1.])
        self.assertAlmostEqual(a[0],b[0])
        self.assertLess(a[0],1.)
        self.assertGreater(a[0],0.)

    def test_invalid(self):
        args=[[1.,2.],[[.5,.5]],[1.,2.],[1.,2.],[.4,.6]]
        for i,v in [(0,[-1.,2.]),(1,[[0.,0.]]),(1,[[1.,-1.]]),(2,[0.,0.]),(3,[np.nan]),(4,[0.,0.]),(4,[.5,.4]),(2,[1.])]:
            other=args.copy()
            other[i]=v
            with self.assertRaises(ValueError):
                optical_depth(*other)
