"""Positive-kernel tests on piecewise linear theoretical transmission curves.

No observed row is sorted, merged, binned, shifted, refitted, or extrapolated.
The units of the abscissa, width and theory grid must match.
"""
import numpy as np
from scipy.special import ndtr


def _vectors(*a, positive=True):
    v = [np.asarray(t, dtype=float) for t in a]
    if not all(x.ndim == 1 and x.size and x.shape == v[0].shape
               and np.isfinite(x).all() and (not positive or np.all(x > 0)) for x in v):
        raise ValueError('invalid, missing or mismatched channels')
    return v


def _band(grid, transmission, x, width, factor=1.):
    e, t = _vectors(grid, transmission)
    x, w = _vectors(x, width, positive=False)
    half = w * factor
    if (e.size < 2 or not (np.diff(e) > 0).all() or np.any(t > 1.) or np.any(w < 0.)
            or np.any(x-half < e[0]) or np.any(x+half > e[-1])):
        raise ValueError('invalid spectrum, passband, or missing support')
    return e, t, x, half


def gaussian(grid, transmission, x, fwhm):
    """Average T, and as a negative control exponentiate the average log T.

    Fully normalized Gaussian truncated at +/-6 sigma. Integrate piecewise
    linear T and, separately, piecewise linear log T against the same kernel
    by analytical zeroth and first moments on each clipped segment.
    """
    e, t, x, half = _band(grid, transmission, x, fwhm, 6./np.sqrt(8.*np.log(2.)))
    eff = np.interp(x, e, t)
    wrong = np.exp(np.interp(x, e, np.log(t)))
    for i in np.flatnonzero(half):
        l, r = x[i] - half[i], x[i] + half[i]
        # Keep both original end knots of every intersecting linear segment.
        s = slice(max(0, np.searchsorted(e, l, 'right') - 1), np.searchsorted(e, r) + 1)
        z = (e[s]-x[i])/(half[i]/6.)
        bounds = z.clip(-6., 6.)
        mass = np.diff(ndtr(bounds))
        moment = -np.diff(np.exp(-.5*bounds**2))/np.sqrt(2.*np.pi)
        # The right basis is (q-z_j)/(z_{j+1}-z_j). Clamp roundoff in the tails.
        right = np.clip((moment-z[:-1]*mass)/np.diff(z), 0., mass)
        weights = np.r_[mass-right, 0.] + np.r_[0., right]
        if abs(weights.sum() - (ndtr(6.) - ndtr(-6.))) > 2.e-10:
            raise ValueError('unresolved Gaussian support')
        weights /= weights.sum()
        eff[i] = weights @ t[s]
        wrong[i] = np.exp(weights @ np.log(t[s]))
    return eff, wrong


def support(grid, transmission, x, half_width, *, leakage=0.):
    """Exact min/max for any normalized nonnegative weights in each interval.

    At most leakage of the conditioned flux may be outside that interval.
    This extra light may have any transmission in [0,1].
    """
    e, t, x, w = _band(grid, transmission, x, half_width)
    if not 0. <= leakage < 1.:
        raise ValueError('invalid leakage fraction')
    a, b = x-w, x+w
    start, end = np.searchsorted(e, a, 'right'), np.searchsorted(e, b)
    left, right = np.interp(a, e, t), np.interp(b, e, t)
    lo, hi = np.minimum(left, right), np.maximum(left, right)
    for i in np.flatnonzero(start < end):
        within = t[start[i]:end[i]]
        lo[i] = min(lo[i], within.min())
        hi[i] = max(hi[i], within.max())
    return (1.-leakage)*lo, (1.-leakage)*hi+leakage


def transfer(upstream, numerator, denominator=None):
    """Bounds on gain times a target/transfer transmission ratio."""
    b, low, high = _vectors(upstream, *numerator)
    if np.any(low > high) or np.any(high > 1.):
        raise ValueError('invalid target bounds')
    if denominator is None:
        return b*low, b*high
    _, l, h = _vectors(b, *denominator)
    if np.any(l > h) or np.any(h > 1.):
        raise ValueError('invalid transfer bounds')
    return b*low/h, b*high/l


def incompatibility(observed, low, high):
    """Lower bounds on fixed-gain MARE and arbitrary common-gain absolute log errors."""
    y, lo, hi = _vectors(observed, low, high)
    if np.any(lo > hi):
        raise ValueError('unordered bounds')
    error = np.maximum(np.maximum(lo-y, y-hi), 0.)
    lower, upper = np.log(y/hi), np.log(y/lo)
    separation = float(lower.max() - upper.min())
    endpoints = np.sort(np.r_[lower, upper])
    # Sum distances to paired endpoints, then subtract each interval's width.
    paired = endpoints[y.size:] - endpoints[:y.size]
    mean_floor = float(np.mean(paired-(upper-lower))) / 2 if separation > 0. else 0.
    return {'outside': int(np.count_nonzero(error)),
            'mare_floor': float(np.mean(error/y)),
            'common_gain_max_abs_log_floor': .5*max(separation, 0.),
            'common_gain_mean_abs_log_floor': max(mean_floor, 0.)}
