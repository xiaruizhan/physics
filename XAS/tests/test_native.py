"""Independent C++17 ABI tests. Only an absent compiler permits a local skip."""
from dataclasses import replace
import shutil
import unittest

import numpy as np

from experiments.native_check import native_kernel, native_report, pack_model, KernelError
from src.embedding import make_model, outgoing_reference, projected_green


@unittest.skipUnless(shutil.which('c++'), "C++17 compiler unavailable")
class TestNativeEmbedding(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        library = native_kernel()
        cls.kernel = library.__enter__()
        cls.addClassCleanup(library.__exit__, None, None, None)

    def test_native_response_matches_outgoing_amplitudes(self):
        m = make_model()
        bands = [-2.375, -0.75, 0., 1.625, 1.75]
        z = np.array(bands) + 1e-10j
        np.testing.assert_allclose(self.kernel.solve(m, z),
                                   [outgoing_reference(e, m) for e in z],
                                   rtol=0, atol=1e-9)

    def test_complex_conjugation_and_variable_length(self):
        m = make_model()
        h = m.onsite[:1].astype(complex)
        h[0, 0, 1] += 0.46j
        h[0, 1, 0] -= 0.46j
        other = replace(m, onsite=h, links=(1+0.5j)*m.links[:1],
                        modes=np.diag([1., 1j]) @ m.modes)
        zs = [-0.45+0.25j, 1.25+0.003j, 3.1+0.1j, -1.e7+0.2j]
        g = self.kernel.solve(other, zs)
        np.testing.assert_allclose(g, [projected_green(z, other, 4) for z in zs],
                                   atol=1e-11, rtol=1e-12)
        self.assertGreater(np.max(abs(g-g.transpose(0, 2, 1))), 0.01)

    def test_abi_rejects_bad_input(self):
        x = pack_model(make_model())
        for index, value, status in [(0, np.nan, 2), (3, 0., 2), (4, 0., 2),
                                     (13, 1., 2), (14, 0.9, 2), (21, np.inf, 2)]:
            with self.subTest(index=index), self.assertRaises(KernelError) as ctx:
                damaged = x.copy()
                damaged[index] = value
                self.kernel.raw(damaged, [0., 0.01])
            self.assertEqual(ctx.exception.status, status)
        for params, grid, length, expected in [
                (x[:-1], [0., 0.1], 8, 1), (x, [0.], 8, 1),
                (x, [0., 0.5], 7, 1), (x, [], 0, 1),
                (x, [0., 0.5, 1., -0.1], 16, 3), (x, [0., 0.], 8, 3),
                (x, [np.nan, 0.1], 8, 3)]:
            with self.assertRaises(KernelError) as ctx:
                self.kernel.raw(params, grid, length)
            self.assertEqual(ctx.exception.status, expected)

    def test_near_singular_is_not_reported_as_a_valid_response(self):
        m = make_model()
        h = m.onsite.copy()
        h[0] = np.ones((2, 2))
        v = m.links.copy()
        v[0] = 0.
        with self.assertRaises(KernelError) as ctx:
            self.kernel.solve(replace(m, onsite=h, links=v), [1.e-18j])
        self.assertEqual(ctx.exception.status, 4)

    def test_native_report(self):
        report = native_report(self.kernel)
        self.assertTrue(report['passed'], report)
        self.assertFalse(report['eligible_for_material_ranking'])


if __name__ == '__main__':
    unittest.main()
