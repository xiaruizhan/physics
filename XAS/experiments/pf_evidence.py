"""Offline invariants, followed optionally by exact private scoring and a fresh solve."""
import json
import math
from hashlib import sha256
from pathlib import Path

import numpy as np

from . import pf_main as pf
from .pf_main import require, canonical

# Keep pre-score and post-score identities separate. No readouts are published.
PACKET = "c4cee0823701b84d882ec8589a4f74be16d29c3fd6e39de94e44a3b4f1783084"
PRIOR = "fb5a343929016e6fc91751f560bf216879e694fe14ba1fc12cdd7b41dfc02783"
REVEAL = "02316d70ad270cabb9c8bc0a83f5734c75564f948d5f08279752d3522823ba75"


def _digest(obj):
    return sha256((json.dumps(obj, ensure_ascii=False, allow_nan=False,
                              sort_keys=True, indent=2)+"\n").encode()).hexdigest()


def check_scores(report):
    n = report["rows"]
    s, control = report["scores"], report["control"]
    keys = ("below", "gap", "above")
    require(set(s) == {"near_edge", *keys} and n == s["near_edge"]["rows"] == control["rows"]
            and n == sum(s[k]["rows"] for k in keys), "incorrect PF denominator")
    for row in (*s.values(), control):
        require(type(row["rows"]) is int and row["rows"] > 0 and all(map(math.isfinite, row.values()))
                and row["bias"] > -1 and row["mare"] >= abs(row["bias"])-1e-14
                and row["mean_abs_log_error"] >= 0, "invalid PF deviation")
    for field in ("mare", "bias", "mean_abs_log_error"):
        mean = sum(s[k][field]*s[k]["rows"] for k in keys)/n
        require(math.isclose(mean, s["near_edge"][field], rel_tol=1.e-12, abs_tol=1.e-13),
                "incorrect PF aggregation")
    require(report["better_than_control"] is (s["near_edge"]["mare"] < control["mare"])
            and math.isclose(report["log_step_per_um"]*pf.FOILS["Nb"]["um"], report["log_step"]),
            "incorrect PF control or step")


def verify(prior, reveal):
    require(prior["packet_sha256"] == PACKET and prior["stage"] == "prediction"
            and reveal["stage"] == "reveal" and not prior["verified_response"]
            and not prior["fit_to_experiment"] and not prior["eligible_for_material_ranking"]
            and prior["admission"] is None and prior["rows"] == 428
            and prior["target"] == 3639 and prior["transfer_sample"] == 3640
            and prior["window_eV_left_closed"] == list(pf.RANGE)
            and prior["foils"] == pf.FOILS and all(reveal[k] == v for k,v in prior.items() if k != "stage"),
            "changed PF protocol or commitment")
    for el in pf.FOILS:
        diag = prior["physics"][el]
        grid = diag["delta_scf_grid_eV"]
        require(math.isclose(diag["delta_scf_eV"], (4*grid["4800"]-grid["2400"])/3)
                and len(set(diag["occupied_subshells"])) == 15
                and 0 <= diag["non_K_interpolation_max_relative_error"]["near_edge"] < 1e-4,
                "PF atomic diagnostics")
    check_scores(reveal)
    require(_digest(prior) == PRIOR and _digest(reveal) == REVEAL, "PF archive differs")


def replay(root, packet_path):
    raw = Path(packet_path).read_bytes()
    require(sha256(raw).hexdigest() == PACKET, "wrong PF packet")
    packet = json.loads(raw)
    require(raw == canonical(packet), "noncanonical PF packet")
    score = pf.reveal(root, packet, expected_sha256=PACKET)
    new, _ = pf.predict(root)
    a,b = (p["prediction"] for p in (packet, new))
    require(all(a[k] == b[k] for k in ("row_index", "energy_eV", "no_contrast_I1"))
            and np.allclose(a["predicted_I1"], b["predicted_I1"], rtol=1e-7, atol=0.),
            "recomputed PF predictions differ")
    return score
