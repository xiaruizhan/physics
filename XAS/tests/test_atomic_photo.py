"""Independent closed forms for a regular p wave and a Coulomb continuum."""
import unittest
import numpy as np

from src import atomic_photo as ap
from src.continuum import stobbe, cross_section


def hydrogen_mesh():
    r = np.arange(1, 4801) * .01
    return r, -1/r, 2*r*np.exp(-r), -.5


class AtomicPhotoTests(unittest.TestCase):
    def test_free_final_wave(self):
        r, v, u, eps = hydrogen_mesh()
        k = np.array([.03, .3, .75, 1., 2., 4.])
        energy = .5*(1+k*k)*ap.HARTREE_EV
        s = ap.photoionization(r, 0*v, u, eps, energy, occupation=1)
        f = 512*k**3 / (3*np.pi*(1+k*k)**5)
        np.testing.assert_allclose(s.sigma_Mb, cross_section(f), rtol=2.e-6)
        self.assertTrue(s.open_channel.all())
        self.assertLess(s.fit_residual.max(), 1.e-6)

    def test_hydrogen_from_asymptotic_normalization(self):
        k = np.array([.6,1.,2.,3.])
        s = ap.photoionization(*hydrogen_mesh(), .5*(1+k*k)*ap.HARTREE_EV,
                               occupation=1, tail_charge=1)
        np.testing.assert_allclose(s.sigma_Mb, cross_section(stobbe(k)), rtol=2.e-6)

    def test_channel_order_and_closed_threshold(self):
        e = np.array([40., 5., ap.HARTREE_EV/2, 40.])
        s = ap.photoionization(*hydrogen_mesh(), e, tail_charge=1)
        np.testing.assert_equal(s.open_channel, [True,False,False,True])
        np.testing.assert_equal(s.sigma_Mb[1:3], [0.,0.])
        self.assertEqual(s.sigma_Mb[0], s.sigma_Mb[-1])
        for_h = ap.photoionization(*hydrogen_mesh(), e[:1], tail_charge=1, occupation=1)
        self.assertAlmostEqual(s.sigma_Mb[0], 2*for_h.sigma_Mb[0], places=9)
        closed = ap.photoionization(*hydrogen_mesh(), e[1:3], tail_charge=1)
        self.assertFalse(closed.open_channel.any())

    def test_absolute_units(self):
        np.testing.assert_allclose(ap.mass_attenuation(np.array([1.,.5]), 12.),
                                   [6.02214076e5/12., 6.02214076e5/24.])
        for value in [0., -1., np.nan]:
            with self.assertRaises(ValueError):
                ap.mass_attenuation(np.array([1.]), value)

    def test_fail_closed(self):
        r,v,u,eps = hydrogen_mesh()
        for args in [(r[::-1],v,u,eps,[55.]), (r,v,2*u,eps,[55.]),
                     (r,v,u,.5,[55.]), (r,v,u,eps,[np.nan]), (r,v,u,eps,[])]:
            with self.assertRaises(ValueError):
                ap.photoionization(*args, tail_charge=1)
        with self.assertRaises(ValueError):
            ap.photoionization(r,v,u,eps,[55.])  # neutral matching on charged potential
        with self.assertRaises(ValueError):
            ap.photoionization(r,v,u,eps,[55.], occupation=3)
        with self.assertRaises(ValueError):
            ap.photoionization(r,v,u,eps,[55.], tail_charge=1, step=.5)

    def test_hydrogenic_charge_scaling(self):
        z = 41
        r, v, u, eps = hydrogen_mesh()
        k = np.array([.6,1.,2.])
        energy = .5*(1+k*k)*ap.HARTREE_EV
        result = ap.photoionization(r/z, v*z**2, u*np.sqrt(z), eps*z**2,
                                    energy*z**2, occupation=1, tail_charge=z)
        np.testing.assert_allclose(z*z*result.sigma_Mb, cross_section(stobbe(k)),
                                   rtol=2.e-6)
