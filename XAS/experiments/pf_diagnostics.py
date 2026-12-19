"""Post-reveal identities on PF channels. No fitting or edits to the sealed prediction."""
import json
import math
from datetime import datetime
from io import BytesIO
from hashlib import sha256
from pathlib import Path
import numpy as np

from . import pf_inputs as source, pf_main as pf, pf_evidence as proof
from .pf_main import require, contrast


def components(x, i0, transfer, pred, observed):
    part = dict(
        calculated_transmission=contrast(x, np.log(pred/(i0*transfer))),
        transfer_ratio=contrast(x, np.log(transfer)),
        observed_attenuation=contrast(x, np.log(i0/observed)),
    )
    total = contrast(x, np.log(pred/observed))
    require(abs(sum(part.values())-total) < 1.e-12, "contrast sign or scale")
    return dict(part, total=total)


def _axes(root, n):
    rec = source.RECORDS[n]
    raw = source._check(source._path(root, n).read_bytes(), rec.file)
    command, measured, time = np.loadtxt(BytesIO(raw), skiprows=14, usecols=(0,1,2),
                                          comments="\x1a", ndmin=2).T
    require(command.size == rec.rows and np.isfinite([command,measured,time]).all(), "PF columns")
    start, end = (datetime.strptime(v,"%H:%M:%S") for v in (rec.start_time,rec.end_time))
    return dict(angles_equal=bool(np.array_equal(command, measured)),
                records=int(command.size), seconds_between_stamps=int((end-start).total_seconds()),
                sum_time_column=float(time.sum()), all_times_one=bool((time == 1.).all()))


def run(root, path, result, paths):
    raw = Path(path).read_bytes()
    require(sha256(raw).hexdigest() == proof.PACKET, "wrong PF packet")
    packet = json.loads(raw)
    require(pf.canonical(packet) == raw, "unexpected packet encoding")
    d = source.load_inputs(root)
    rows = pf.grid(d)
    x = d.nb_energy[rows]
    obs = source.open_target(root)[rows]
    v = packet["prediction"]
    require(v["energy_eV"] == x.tolist() and v["row_index"] == rows.tolist(), "alignment")
    predicted = np.asarray(v["predicted_I1"])
    gap = (x >= packet["physics"]["Nb"]["delta_scf_eV"]) & (x < pf.EDGE)
    abs_rel = np.abs(predicted/obs - 1.)
    report = dict(post_reveal=True, fit_to_experiment=False, admission=None,
                  source_packet=proof.PACKET, axes={str(k): _axes(root,k) for k in source.RECORDS},
                  contributions=components(x,d.nb_i0[rows],pf.ratio(d,x),predicted,obs),
                  absolute_error_fraction_in_gap=float(abs_rel[gap].sum()/abs_rel.sum()),
                  aichi_log_step_per_um={k:r["near_edge"]["step"]["M"]/12.7
                                         for k,r in paths["cases"]["Nb"]["targets"].items()})
    verify(report,result,paths)
    return report


def verify(r, result, paths):
    require(r["post_reveal"] is True and r["admission"] is None and r["fit_to_experiment"] is False
            and r["source_packet"] == proof.PACKET == result["packet_sha256"], "scope changed")
    for key, seconds in [("3639",181),("3640",180)]:
        n = result["source_records"][key]["rows"]
        require(r["axes"][key] == dict(angles_equal=True, records=n, seconds_between_stamps=seconds,
                sum_time_column=float(n), all_times_one=True), "PF timing conflict missing")
    c = r["contributions"]
    require(set(c) == {"calculated_transmission","transfer_ratio","observed_attenuation","total"}
            and abs(sum(v for k,v in c.items() if k != "total")-c["total"]) < 1.e-12
            and abs(c["total"]-result["log_step"]) < 1.e-12, "incorrect step")
    gap, near = (result["scores"][w] for w in ("gap","near_edge"))
    require(math.isclose(r["absolute_error_fraction_in_gap"],
            gap["mare"]*gap["rows"]/(near["mare"]*near["rows"]),rel_tol=1.e-12),
            "wrong error fraction")
    targets = paths["cases"]["Nb"]["targets"]
    require(set(r["aichi_log_step_per_um"]) == set(targets) and all(
        math.isclose(r["aichi_log_step_per_um"][k]*12.7,v["near_edge"]["step"]["M"], rel_tol=1.e-12)
        for k,v in targets.items()), "inconsistent Aichi comparison")
