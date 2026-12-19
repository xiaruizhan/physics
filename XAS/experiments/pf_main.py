"""KEK-PF BL9C: condition on an absorbing foil and predict the other main arm.

One target, two independent atomic solves. Opening a held-out observation is a
separate operation requiring a digest from an earlier, external commitment.
"""
from hashlib import sha256
from pathlib import Path

import numpy as np
from . import pf_inputs
from .zirconium import canonical
from src.atomic_foil import sections_e1


VERSION = "PF-Main/1"
EDGE = 18985.6
RANGE = (EDGE - 50., EDGE + 100.)
FOILS = {
    "Nb": dict(Z=41, um=18., g_cm3=8.570, g_mol=92.90637),
    "Zr": dict(Z=40, um=10., g_cm3=6.506, g_mol=91.222),
}


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def good(array):
    return np.all(np.isfinite(array)) and np.all(array > 0.)


def depth(el, mb):
    f = FOILS[el]
    sigma = np.asarray(mb, float)
    require(np.all(np.isfinite(sigma)) and np.all(sigma >= 0.), "bad optical cross section")
    atoms_cm2 = 6.02214076e23 * f["g_cm3"] * f["um"] * 1.e-4 / f["g_mol"]
    return atoms_cm2 * sigma * 1.e-18


def compute_depths(x):
    tau, physics = {}, {}
    for el, spec in FOILS.items():
        sigma, diagnostics = sections_e1(spec["Z"], {"near_edge": RANGE}, {"near_edge": x})
        tau[el] = depth(el, sigma["near_edge"])
        physics[el] = diagnostics
    return tau, physics


def contrast(x, log_error):
    # Subtract log means, do not correct the counts or rescale the prediction.
    lo, hi = (x >= EDGE-45.) & (x < EDGE-25.), (x >= EDGE+20.) & (x < EDGE+40.)
    require(lo.any() and hi.any() and x.shape == log_error.shape
            and np.isfinite(log_error).all(), "missing contrast window")
    return float(log_error[hi].mean() - log_error[lo].mean())


def grid(d):
    for v in d:
        require(v.ndim == 1 and v.size > 1 and good(v), "invalid PF series")
    require(d.zr_energy.shape == d.zr_i0.shape == d.zr_i1.shape
            and d.nb_energy.shape == d.nb_i0.shape, "PF shape mismatch")
    for x in (d.zr_energy, d.nb_energy):
        require((np.diff(x) >= 0).all() and x[0] <= RANGE[0] and x[-1] >= RANGE[1],
                "invalid energy order or incomplete window")
    rows = np.flatnonzero((d.nb_energy >= RANGE[0]) & (d.nb_energy < RANGE[1]))
    contrast(d.nb_energy[rows], np.zeros(rows.size))
    return rows


def ratio(d, x):
    e, i = np.unique(d.zr_energy, return_index=True)
    r = np.add.reduceat(d.zr_i1, i) / np.add.reduceat(d.zr_i0, i)
    interp = np.interp(x, e, r, left=np.nan, right=np.nan)
    require(good(interp), "no Zr response or extrapolation")
    return interp


def transfer(d, rows, tau):
    e = d.nb_energy[rows]
    require(set(tau) == set(FOILS) and all(t.shape == e.shape and good(t)
                                           for t in tau.values()), "invalid foil depths")
    control = d.nb_i0[rows] * ratio(d, e)
    pred = control * np.exp(tau["Zr"] - tau["Nb"])
    require(good(pred) and good(control), "nonpositive transfer")
    return pred, control


def _info(d):
    return dict(pf_inputs.manifest(d), version=VERSION, window_eV_left_closed=list(RANGE),
                edge_for_windows_eV=EDGE, foils=FOILS, model="RLDA-E1-neutral-DeltaSCF/all",
                target=3639, transfer_sample=3640, fit_to_experiment=False,
                independent_blind_test=False, eligible_for_material_ranking=False, admission=None)


def predict(root):
    d = pf_inputs.load_inputs(root)
    rows = grid(d)
    x = d.nb_energy[rows]
    tau, physics = compute_depths(x)
    pred, control = transfer(d, rows, tau)
    point = dict(row_index=rows.tolist(), energy_eV=x.tolist(),
                 predicted_I1=pred.tolist(), no_contrast_I1=control.tolist())
    info = dict(_info(d), rows=int(rows.size), physics=physics)
    packet = dict(info, prediction=point)
    return packet, dict(info, packet_sha256=sha256(canonical(packet)).hexdigest(), stage="prediction")


def metrics(delta):
    require(delta.size and np.isfinite(delta).all() and np.all(delta > -1.), "invalid deviation")
    return dict(rows=int(delta.size), mare=float(np.abs(delta).mean()), bias=float(delta.mean()),
                mean_abs_log_error=float(np.abs(np.log1p(delta)).mean()))


def reveal(root, packet, *, expected_sha256, local_points=None):
    require(sha256(canonical(packet)).hexdigest() == expected_sha256, "uncommitted prediction")
    d = pf_inputs.load_inputs(root)
    rows = grid(d)
    info = dict(_info(d), rows=int(rows.size), physics=packet["physics"])
    require(packet == dict(info, prediction=packet["prediction"]), "changed evidence")
    point = packet["prediction"]
    x = d.nb_energy[rows]
    require(set(point) == {"row_index", "energy_eV", "predicted_I1", "no_contrast_I1"}
            and point["row_index"] == rows.tolist() and point["energy_eV"] == x.tolist(),
            "unexpected native positions")
    pred, base = [np.asarray(point[k], float) for k in ("predicted_I1", "no_contrast_I1")]
    require(pred.shape == base.shape == x.shape and good(pred) and good(base)
            and np.array_equal(base, d.nb_i0[rows] * ratio(d, x)), "bad prediction or control")
    onset = info["physics"]["Nb"]["delta_scf_eV"]
    regions = {"near_edge": np.ones(x.size, bool), "below": x < onset,
               "gap": (x >= onset) & (x < EDGE), "above": x >= EDGE}
    require(RANGE[0] < onset < EDGE and all(mask.any() for mask in regions.values()),
            "insufficient data to distinguish thresholds")
    if local_points is not None:
        path = Path(local_points).resolve()
        require(path.parent.is_dir() and not path.exists()
                and not path.is_relative_to(Path(__file__).resolve().parents[2]), "private path only")
    observed = pf_inputs.open_target(root)
    require(observed.shape == d.nb_energy.shape and good(observed), "invalid target")
    y = observed[rows]
    delta = pred / y - 1.
    signed_step = contrast(x, np.log(pred / y))
    scores = {key: metrics(delta[mask]) for key, mask in regions.items()}
    control = metrics(base/y - 1.)
    if local_points is not None:
        with path.open("xb") as f:
            f.write(canonical(dict(point, observed_I1=y.tolist())))
    return dict(info, packet_sha256=expected_sha256, stage="reveal", scores=scores,
                control=control, better_than_control=scores["near_edge"]["mare"] < control["mare"],
                log_step=signed_step, log_step_per_um=signed_step/FOILS["Nb"]["um"])
