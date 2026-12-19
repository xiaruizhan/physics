"""Frozen post-edge comparison. No optimization, peak alignment or extrapolation."""
import numpy as np

GRID = np.linspace(10., 40., 121)
AXES = ('nominal', 'threshold', 'electron')


def require(condition, name):
    if not condition:
        raise ValueError(name)


def axis_set(omega, edge, k0, e0):
    return dict(zip(AXES, (omega-edge, omega-k0, omega-k0+e0), strict=True))


def axes(a, chemical, edge):
    require(a.ndim == 2 and a.shape[1] == 6 and np.isfinite(a).all(), 'xmu columns')
    w, e, k, mu, mu0, chi = a.T
    require(np.all(np.diff(w) > 0) and np.all(np.diff(k) > 0), 'unordered')
    # One FSR output prints -1.73e-8 A^-1 at zero. Require an isolated crossing.
    idx = np.flatnonzero(np.abs(k) < 1e-6)
    require(idx.size == 1 and 0 < idx[0] < len(w)-1, 'k=0 not isolated')
    j = idx[0]
    residual = dict(photon_electron_span_eV=float(np.ptp(w-e)),
                    header_eV=float(abs(e[j]-chemical)),
                    dispersion_eV=float(np.max(abs(e-e[j]-3.81*k*abs(k)))),
                    difference=float(np.max(abs(mu-mu0-chi))))
    # Rounded header, rounded 3.81 eV A², ten significant digits in response.
    bounds = dict(photon_electron_span_eV=1e-6, header_eV=.0051,
                  dispersion_eV=.002, difference=2e-8)
    for key in bounds:
        require(residual[key] <= bounds[key], key)
    meta = dict(k0_eV=float(w[j]), offset_eV=float(w[j]-edge),
                electron_at_k0_eV=float(e[j]), residuals=residual)
    return meta, axis_set(w, edge, w[j], e[j])


def norm(y):
    y = np.asanyarray(y, dtype=float)
    require(y.shape == GRID.shape and np.isfinite(y).all(), 'invalid curve')
    scale = np.trapezoid(y, GRID)/(GRID[-1]-GRID[0])
    require(scale > 0 and np.isfinite(scale), 'invalid integral')
    return y/scale


def interp(x, y, target):
    require(x.ndim == 1 and len(x) > 1 and y.shape == x.shape and
            np.isfinite(x).all() and np.isfinite(y).all() and
            np.all(np.diff(x) > 0), 'invalid samples')
    require(x[0] <= target[0] and target[-1] <= x[-1], 'extrapolation')
    return np.interp(target, x, y)


def on_grid(x, y):
    return norm(interp(x, y, GRID))


def preedge(e, y):
    z = np.arange(-75., -24.)
    f = np.polynomial.Polynomial.fit(z, interp(e, y, z), 1)
    return norm(interp(e, y, GRID)-f(GRID))


def compare_replicas(runs):
    require(len(runs) == 3 and all(r.keys() == runs[0].keys() for r in runs), 'missing repeat')
    d = max(float(np.max(abs(v-runs[0][k]))) for run in runs for k,v in run.items())
    require(d <= 1e-7, 'unstable repeats')
    return d


def assess(y, scans):
    diff = y - np.array(list(scans.values()))
    by_scan = np.mean(abs(diff), axis=1)
    bias = np.trapezoid(diff*GRID, GRID, axis=1)/30
    return dict(mae=float(np.mean(by_scan)),
                scans=dict(zip(scans, by_scan.tolist(), strict=True)),
                slope_mae_per_eV=float(np.mean(abs(np.gradient(diff, GRID, axis=1)))),
                centroid_bias_eV=float(np.mean(bias)), centroid_mae_eV=float(np.mean(abs(bias))))


def summarize(rows):
    return float(np.mean([r['mae'] for r in rows]))
