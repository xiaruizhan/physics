"""Transmission expectation for a calibrated detector pair, without counting noise."""
import numpy as np


def optical_depth(attenuation, response, flux, paths, fractions):
    """Return -log(It/I0) after averaging paths and integrating the passband.

    response[i,j] includes quadrature weights from true energy j to setting i.
    Use matching units, e.g. Mb and column density in 10^22 atoms/m².
    Detector gains and dark offsets must be calibrated separately.
    """
    mu, kernel, phi, d, p = (
        np.asarray(a,dtype=float) for a in (attenuation,response,flux,paths,fractions))
    if (mu.ndim!=1 or d.ndim!=1 or p.shape!=d.shape or phi.shape!=mu.shape or
            kernel.ndim!=2 or kernel.shape[1]!=mu.size or not kernel.shape[0] or
            any(not np.isfinite(a).all() or np.any(a<0) for a in (mu,kernel,phi,d,p))
            or not np.isclose(p.sum(),1.,atol=1e-12,rtol=0)):
        raise ValueError('invalid nonnegative spectrum, passband, flux or path distribution')
    with np.errstate(divide='ignore'):
        weights = np.log(kernel)+np.log(phi)
        beam = np.logaddexp.reduce(weights,axis=1)
        if not np.isfinite(beam).all():
            raise ValueError('no incident light in passband')
        trans = np.logaddexp.reduce(np.log(p)[:,None]-np.outer(d,mu),axis=0)
        signal = np.logaddexp.reduce(weights+trans,axis=1)
    return beam-signal
