"""Post-reveal numerical audit of PF-Main/1. No new physics or refitting.

The neutral RLDA solver, angular weights, atomic constants, grid prescription
and committed K thresholds are shared. Independent steps are the reader,
full 3x3 propagation, boundary solve, interpolation and scoring. This uses
only the two previously revealed files. CI needs neither file nor C++.

Run from XAS with python3 -B -m experiments.pf_crosscheck --atlas-root ../../..
    --packet ../../studies/atlas/pf-predictions.json
"""
import argparse
from bisect import bisect_right
from hashlib import sha256
import json
import math
from pathlib import Path

import numpy as np
from scipy.interpolate import BarycentricInterpolator, CubicSpline
from scipy.special import spherical_jn, spherical_yn

from src.rel_atom import solve
from src.atomic_photo import HARTREE_EV, ALPHA, BOHR_M
from src.spinor import branches

RESULTS = Path(__file__).resolve().parents[1] / "results"
PACKET = "c4cee0823701b84d882ec8589a4f74be16d29c3fd6e39de94e44a3b4f1783084"
EDGE = 18985.6


def _require(test, message):
    if not test:
        raise ValueError(message)


def _propagate(generators, step, q0):
    """Apply the ordered product of the short-step transfer matrices to (1,q0,0).

    A and B are cell generators at Gaussian nodes. For their Magnus generator
    G, the traceless 2x2 block and vanishing third column imply G^3 = s G.
    Evaluate exp(G) through degree ten, then reduce adjacent cells in pairs.
    """
    a, b = generators[:, :, 0], generators[:, :, 1]
    h = step[:, None, None, None]
    g = .5*h*(a+b) + np.sqrt(3.)/12*h*h*(b@a-a@b)
    square = g@g
    s = square[:, :, 0, 0]
    _require(np.all(np.abs(s) < .1), "cell exceeds exponential series range")
    odd = 1 + s*(1/6 + s*(1/120 + s*(1/5040 + s/362880)))
    even = .5 + s*(1/24 + s*(1/720 + s*(1/40320 + s/3628800)))
    mats = np.eye(3) + odd[..., None, None]*g + even[..., None, None]*square
    while len(mats) > 1:
        m = len(mats)//2
        pairs = mats[1:2*m:2] @ mats[:2*m:2]
        mats = pairs if len(mats) == 2*m else np.concatenate((pairs, mats[-1:]))
    return mats[0] @ np.array([1., q0, 0.])


def _amplitude(atom, key, kap, energy):
    c = atom.c
    gamma = np.sqrt(kap*kap - (atom.Z/c)**2)
    q0 = c*(gamma+kap)/atom.Z if kap > 0 else -atom.Z/(c*(gamma-kap))
    k = np.sqrt(energy*(2 + energy/c**2))
    end, start = 46., 1.e-7
    h = .045/max(k.max(), .1)
    join = min(end, h/.009)
    r0 = np.geomspace(start, join, 1 + int(np.ceil(np.log(join/start)/.009)))
    r = np.r_[r0, np.linspace(join, end, 1 + int(np.ceil((end-join)/h)))[1:]]
    dr = np.diff(r)
    t = r[:-1, None] + dr[:, None]*(.5 + np.array([-1, 1])/np.sqrt(12.))
    v = CubicSpline(atom.r, atom.r*atom.v)(t)/t
    p = t*CubicSpline(atom.r, atom.large[key])(t)
    q = t*CubicSpline(atom.midpoints, atom.small[key])(t)
    final = []
    # Cap resident cells per chunk. Only the propagated endpoint is retained.
    chunks = max(1, int(np.ceil(energy.size*len(t)/160000)))
    for block in np.array_split(energy, chunks):
        a = np.zeros((len(t), len(block), 2, 3, 3))
        a[..., 0, 0] = -kap/t[:, None, :]
        a[..., 1, 1] = kap/t[:, None, :]
        a[..., 0, 1] = (block[None, :, None]-v[:, None, :])/c + 2*c
        a[..., 1, 0] = -(block[None, :, None]-v[:, None, :])/c
        a[..., 2, 0] = p[:, None, :]
        a[..., 2, 1] = q[:, None, :]
        final.append(_propagate(a, dr, q0))
    big, small, dipole = np.concatenate(final).T
    ell = kap if kap > 0 else -kap-1
    x = end*k
    j, y = spherical_jn(ell, x), spherical_yn(ell, x)
    match = np.stack((np.stack((x*j, x*y), axis=-1),
                      np.stack((j+x*spherical_jn(ell, x, True),
                                y+x*spherical_yn(ell, x, True)), axis=-1)), axis=1)
    rhs = np.stack((big, ((2*c+energy/c)*small-kap*big/end)/k), axis=1)
    coeff = np.linalg.solve(match, rhs[..., None])[..., 0]
    return dipole/np.linalg.norm(coeff, axis=1)*np.sqrt((2+energy/c**2)/(np.pi*k))


def _shell(atom, key, photons, threshold):
    out = np.zeros_like(photons)
    opened = photons > threshold
    if opened.any():
        e = (photons[opened]-threshold)/HARTREE_EV
        out[opened] = sum(p*_amplitude(atom, key, k, e)**2 for k, p in branches(atom.kappa[key]))
    return out*(4*np.pi**2*ALPHA*BOHR_M**2/3.e-22)*atom.occupations[key]*photons/HARTREE_EV


def _depth(z, density, mass, thickness_um, x, levels):
    atom = solve(z, intervals=2400, tol=1.e-10)
    _require(atom.converged, "neutral RLDA failed")
    d = levels["delta_scf_grid_eV"]
    onset = (4*d["4800"]-d["2400"])/3
    _require(abs(onset-levels["delta_scf_eV"]) < 1.e-10, "inconsistent archived threshold")
    nodes = EDGE+25. + 75.*np.cos(np.pi*(np.arange(8)+.5)/8)
    outer = sum(_shell(atom, key, nodes, -HARTREE_EV*atom.eigenvalues[key])
                for key in atom.occupations if key != "1s1/2")
    weights = (-1.)**np.arange(8)*np.sin(np.pi*(np.arange(8)+.5)/8)
    sigma = _shell(atom, "1s1/2", x, onset) + BarycentricInterpolator(nodes, outer, wi=weights)(x)
    _require(np.all(np.isfinite(sigma)) and np.all(sigma > 0.), "invalid audit cross sections")
    return sigma*6.02214076e23*density*thickness_um*1.e-22/mass


def _linear(x, y, k):
    _require(x[0] <= k <= x[-1], "outside Zr support")
    j = min(bisect_right(x, k), len(x)-1)
    return y[j-1]+(k-x[j-1])/(x[j]-x[j-1])*(y[j]-y[j-1])


def _mean(a):
    _require(len(a) > 0, "empty window")
    return math.fsum(a)/len(a)


def _contrast(x, a):
    return (_mean(a[(x >= EDGE+20) & (x < EDGE+40)])
            - _mean(a[(x >= EDGE-45) & (x < EDGE-25)]))


def _read(root, record):
    raw = (Path(root)/"源数据/日本/nims_mdr_xdi"/record["uid"]/"spectrum_source.dat").read_bytes()
    _require(sha256(raw).hexdigest() == record["archived_file_sha256"], "file mismatch")
    lines = raw.rstrip(b"\r\n\x1a ").splitlines()
    table = np.array([list(map(float, line.split())) for line in lines[14:]])
    _require(table.shape == (record["rows"], 5) and np.isfinite(table).all(), "malformed PF scan")
    command, angle, dwell, i0, i1 = table.T
    x = np.array([12398.41984332/(6.27102*math.sin(math.radians(t))) for t in angle])
    # The committed scans happen to be strictly increasing. This post-hoc
    # implementation checks this property instead of changing the formal protocol.
    _require(np.all(np.diff(x) > 0.) and np.all(i0 > 0.) and np.all(i1 > 0.), "unexpected PF readings")
    return x, i0, i1, {"same_angle_columns": bool(np.array_equal(command, angle)),
                       "nominal_dwell_sum_s": math.fsum(dwell)}


def run(root, packet_path):
    raw = Path(packet_path).read_bytes()
    _require(sha256(raw).hexdigest() == PACKET, "unexpected PF packet")
    packet = json.loads(raw)
    data = packet["prediction"]
    n, n0, n1, n_meta = _read(root, packet["source_records"]["3639"])
    z, z0, z1, z_meta = _read(root, packet["source_records"]["3640"])
    win = (n >= EDGE-50.) & (n < EDGE+100.)
    x, y = n[win], n1[win]
    _require(data["row_index"] == np.flatnonzero(win).tolist()
             and np.max(abs(data["energy_eV"]-x)) < 1.e-9, "unaligned PF grid")
    ratio = z1/z0
    b = n0[win]*np.array([_linear(z, ratio, k) for k in x])
    levels = packet["physics"]
    nb_tau = _depth(41, 8.570, 92.90637, 18., x, levels["Nb"])
    zr_tau = _depth(40, 6.506, 91.222, 10., x, levels["Zr"])
    prediction = b*np.exp(zr_tau-nb_tau)
    frozen = np.asarray(data["predicted_I1"])
    delta = prediction/frozen-1.
    parts = {"nb_measured_attenuation": _contrast(x, np.log(n0[win]/y)),
             "nb_model_attenuation": _contrast(x, nb_tau),
             "zr_measured_transmission": _contrast(x, np.log(b/n0[win])),
             "zr_model_attenuation": _contrast(x, zr_tau)}
    result = dict(version="PF-Main/1-crosscheck", stage="post_reveal", packet_sha256=PACKET,
                  independent_physical_model=False, eligible_for_material_ranking=False,
                  shared=["RLDA initial state solver", "K thresholds", "angular weights",
                          "radial grid prescription", "atomic constants"],
                  rows=len(x), acquisition={"3639": n_meta, "3640": z_meta},
                  max_prediction_relative_error=float(max(abs(delta))),
                  mean_prediction_relative_error=_mean(abs(delta)),
                  max_control_relative_error=float(max(abs(b/data["no_contrast_I1"]-1))),
                  mare=_mean(abs(prediction/y-1)), frozen_mare=_mean(abs(frozen/y-1)),
                  control_mare=_mean(abs(b/y-1)), log_step=_contrast(x, np.log(prediction/y)),
                  log_step_terms=parts)
    verify(result)
    return result


def verify(report):
    """Portable internal checks against the committed PF scores, without any raw data."""
    json.dumps(report, allow_nan=False)
    ref = json.loads((RESULTS/"pf-reveal.json").read_text())
    _require(report["version"] == "PF-Main/1-crosscheck" and report["stage"] == "post_reveal"
             and report["packet_sha256"] == ref["packet_sha256"] == PACKET
             and report["rows"] == ref["rows"] == 428 and report["independent_physical_model"] is False
             and report["eligible_for_material_ranking"] is False, "audit scope changed")
    _require(0 <= report["mean_prediction_relative_error"] <= report["max_prediction_relative_error"] < 1.e-7
             and 0 <= report["max_control_relative_error"] < 1.e-9, "numerical discrepancy")
    _require(abs(report["frozen_mare"] - ref["scores"]["near_edge"]["mare"]) < 1.e-12
             and abs(report["control_mare"] - ref["control"]["mare"]) < 1.e-9
             and abs(report["mare"] - report["frozen_mare"]) < 1.e-7, "incorrect PF scoring")
    t = report["log_step_terms"]
    total = (t["nb_measured_attenuation"] - t["nb_model_attenuation"]
             + t["zr_measured_transmission"] + t["zr_model_attenuation"])
    _require(abs(total-report["log_step"]) < 1.e-10 and abs(total-ref["log_step"]) < 1.e-7,
             "inconsistent contrast decomposition")
    return True


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--atlas-root", type=Path, required=True)
    parser.add_argument("--packet", type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(run(args.atlas_root, args.packet), indent=2, allow_nan=False))
