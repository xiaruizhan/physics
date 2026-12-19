"""Geometry and algebraic tests for the four-channel finite cluster."""
from pathlib import Path
import unittest

import numpy as np

from src.cluster import (read_cluster, build_operator, dense_tensor, embedded_tensor,
                         loss_tensor, projected_loss)


ROOT = Path(__file__).resolve().parents[2]/'calculation/engine/inputs'


class TestCluster(unittest.TestCase):
    def setUp(self):
        self.fe = read_cluster(ROOT/'FeO/base.inp')

    def test_real_coordinates_and_complete_shells(self):
        pd = read_cluster(ROOT/'Pd/base.inp')
        for geom, shell_counts, source_count, label in [
                (self.fe, [1, 6, 12, 8], 251, 'O'),
                (pd, [1, 12, 6, 24], 141, 'Pd')]:
            self.assertEqual(geom.source_count, source_count)
            self.assertEqual(np.bincount(geom.shell).tolist(), shell_counts)
            self.assertEqual({s for s, j in zip(geom.labels, geom.shell) if j == 1}, {label})
            np.testing.assert_allclose(geom.xyz[geom.absorber], 0.)
            self.assertEqual(len(geom.source_hash), 64)

    def test_two_site_coulomb_derivatives_and_parity(self):
        h = build_operator([[0., 0., 0.], [2., 0., 0.]])
        link = np.array([[.5, -.25, 0., 0.], [.25, -.25, 0., 0.],
                         [0., 0., .125, 0.], [0., 0., 0., .125]])
        np.testing.assert_allclose(h[:4, 4:], link)
        np.testing.assert_allclose(h[4:, :4], link.T)
        np.testing.assert_allclose(h[:4, :4], np.diag([0., .25, -.125, -.125]))
        np.testing.assert_allclose(h[4:, 4:], h[:4, :4])

    def test_exact_embedding_against_all_eigenstates(self):
        # Asymmetric polyhedron, off-center source, inner sites in nongeometric order.
        xyz = np.array([[1., 1., 1.], [1., 3., 1.], [0., .2, -.3], [0., 0., 2.]])
        h = build_operator(xyz)
        energies = np.array([.08+.005j, -.4+.09j, 2.+.02j])
        eig, vec = np.linalg.eigh(h)
        p = vec[9:12]
        ref = np.array([(p/(z-eig)) @ p.T for z in energies])
        np.testing.assert_allclose(dense_tensor(h, 2, energies), ref, atol=1e-11)
        for inner in ([2], [3, 2], [3, 0, 2], [1, 2, 0, 3]):
            got = embedded_tensor(h, 2, inner, energies)
            np.testing.assert_allclose(got, ref, atol=1e-11)
            self.assertGreater(np.min(np.linalg.eigvalsh(loss_tensor(got))), 0.)
            pol = np.array([1., 1j, 0.])/np.sqrt(2.)
            np.testing.assert_allclose(projected_loss(got, pol),
                                       -np.imag(pol.conj() @ ref @ pol), atol=1e-11)

    def test_operator_covariance_and_lost_cartesian_mixing(self):
        x = self.fe.xyz @ np.array([[1., 0., .2], [0., 1., 0.], [0., 0., 1.]])
        h = build_operator(x)
        r = np.array([[-2., -2., 1.], [2., -1., 2.], [-1., 2., 2.]])/3.
        u = np.eye(4)
        u[1:, 1:] = r
        rotation = np.kron(np.eye(len(x)), u)
        np.testing.assert_allclose(build_operator(x@r.T+[3., -1., .5]),
                                   rotation @ h @ rotation.T, atol=1e-12)
        z = np.array([.02+.04j, .5+.07j])
        correct = dense_tensor(h, 0, z)
        changed = embedded_tensor(h, 0, [0], z, diagonal_only=True)
        self.assertGreater(np.max(np.abs(correct - changed)), .001)

    def test_invalid_cluster_and_retarded_problem(self):
        for xyz in ([[0., 0., 0.], [0., 0., 0.]], [[0., 0., 0.], [np.inf, 0., 0.]],
                    [[0., 1.], [1., 2.]]):
            with self.assertRaises(ValueError):
                build_operator(xyz)
        h = np.eye(8)
        for inner, energies in (([1], [1j]), ([0, 0], [1j]), ([0, 2], [1j]),
                                ([0], [1j, -.1j]), ([0], []), ([0], [np.nan+1j])):
            with self.assertRaises(ValueError):
                embedded_tensor(h, 0, inner, energies)
        h[0, 2] = 1.
        with self.assertRaises(ValueError):
            dense_tensor(h, 0, [1j])
        with self.assertRaises(ValueError):
            projected_loss(np.eye(3), [0, 0, 0])

    def test_cubic_geometry_alone_can_hide_incorrect_embedding(self):
        from experiments.cluster_check import run
        report = run()
        self.assertTrue(report['passed'])
        self.assertFalse(report['eligible_for_material_ranking'])
        for case in report['cases'].values():
            original = case['original']['boundaries']
            strained = case['synthetic_strain']['boundaries']
            self.assertLess(original[0]['diagonal_sigma_vs_dense_max_abs'], 1.e-10)
            self.assertGreater(original[1]['diagonal_sigma_vs_dense_max_abs'], .1)
            self.assertGreater(strained[0]['diagonal_sigma_vs_dense_max_abs'], .1)
            self.assertGreater(strained[0]['diagonal_sigma_rotation_defect'], .1)
