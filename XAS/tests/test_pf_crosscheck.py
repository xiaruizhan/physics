"""No laboratory data, file opening, target inference or native build in CI."""
from pathlib import Path
import json
import unittest

import numpy as np

from experiments import pf_crosscheck as check


class IndependentPF(unittest.TestCase):
    def test_rotation_and_dipole_integral(self):
        # P=cos(r), Q=sin(r), accumulated integral of P=sin(r).
        h = np.linspace(0.001, 0.04, 101)
        g = np.broadcast_to(np.array([[0., -1., 0.], [1., 0., 0.], [1., 0., 0.]]),
                            (len(h), 1, 2, 3, 3))
        y = check._propagate(g, h, 0.)[0]
        exact = [np.cos(h.sum()), np.sin(h.sum()), np.sin(h.sum())]
        np.testing.assert_allclose(y, exact, atol=3.e-14, rtol=0.)

    def test_ordered_gauss_nodes_and_commutator_sign(self):
        # P=1, Q'=1, M'=r Q, hence M(h)=h^3/3. Reversing the Gauss
        # commutator gives h^3/6 despite an unchanged spinor.
        length = .07
        a = np.zeros((1, 1, 2, 3, 3))
        a[..., 1, 0] = 1.
        a[..., 2, 1] = length*(.5 + np.array([-1., 1.])/np.sqrt(12.))
        y = check._propagate(a, np.array([length]), 0.)[0]
        np.testing.assert_allclose(y, [1., length, length**3/3], atol=1.e-15, rtol=0.)

    def test_noncommuting_cells_must_stay_in_time_order(self):
        a = np.zeros((3, 2, 2, 3, 3))
        a[0, :, :, 1, 0] = 1.
        a[1, :, :, 0, 1] = 1.
        a[2, :, :, 2, 0] = 1.
        out = check._propagate(a, np.array([.1, .2, .3]), 0.)
        np.testing.assert_allclose(out, [[1.02, .1, .306]]*2, atol=1.e-14)

    def test_does_not_silently_extrapolate(self):
        x = np.array([1., 2., 4.])
        self.assertEqual(check._linear(x, 2*x, 3.), 6.)
        with self.assertRaises(ValueError):
            check._linear(x, 2*x, .9)

    def test_log_contrast_definition(self):
        x = 18985.6 + np.array([-45., -35., -25., 20., 39., 40.])
        y = np.array([1., 2., 100., 3., 4., 100.])
        self.assertAlmostEqual(check._contrast(x, y), 2.)
        self.assertAlmostEqual(check._contrast(x, y + 3.), 2.)

    def test_report(self):
        p = Path(__file__).resolve().parents[1] / 'results/pf-crosscheck.json'
        report = json.loads(p.read_text())
        check.verify(report)
        for field, value in [('rows', 427), ('independent_physical_model', True),
                             ('max_prediction_relative_error', .1), ('mare', .5)]:
            with self.assertRaises(ValueError):
                check.verify(dict(report, **{field: value}))


if __name__ == "__main__":
    unittest.main()
