"""Offline Aichi SR BL5S1 Ti K acquisition checks. No candidate or phase fitting."""
from __future__ import annotations

import argparse
from dataclasses import dataclass, replace
from datetime import datetime
import hashlib
import io
from itertools import combinations
import json
from pathlib import Path
import re

import numpy as np

# h [J s] * c [m/s] / e [C], converted to eV Å. SI defining constants.
HC = 6.62607015e-34 * 299792458 / 1.602176634e-19 * 1e10
D = 3.13553
GRID = np.arange(4936., 4996.25, .5)
FILES = ("spectrum_source.dat", "metadata.json", "primary.tsv", "source_api.json")


@dataclass(frozen=True)
class Source:
    uid: str
    product: str
    date: str
    doi_number: int
    digests: tuple[str, ...]

    @property
    def doi(self):
        return f"https://doi.org/10.48505/nims.{self.doi_number}"


PHASES = {
    "anatase": Source("7069e04d-7fa2-48ac-9f3d-d8d248b19ab0", "TIO17PB", "2022-09-16", 3936, (
        "9ca3a6915c762c0109633de6fdc03002fdceaccaeed310a6c6081c16d84f17ae",
        "21b18b0a494576af7d253b145b806dc7f719578e80dab49c92a84d97f8f97222",
        "0ab5b33c6b89160d916f7e2d9bdf4e21f3a0b2578158de4209310e11ecbfc9a6",
        "60ca231181edd9beff9a0a1aa8e01e11c5784e6bd34d1a5021bcc29bbc46e11d")),
    "rutile": Source("749ba36f-86f5-4cc0-a487-e4d73aa4f430", "TIO14PB", "2021-10-13", 3938, (
        "28ec521449f82bfed41b7329aceae891bf28345192e59f70cafeb71449c5e9f5",
        "36a32719619a6399d150ac6e8319ce1fe121b4c1678a074d41121cf069047359",
        "83fdc892b07426201692be34a5a7c1056df0be20022b2600e212bce04a525566",
        "3df6174281bc417981b51af43f657d03a4d996eb56915dd9e52c1db31b6109c6")),
    "brookite": Source("4c66eca7-5ce1-4e93-a2d0-ad6e283763a8", "TIO19PB", "2021-10-13", 3937, (
        "3399800ad8284ede0558b7332907f43f5ab628390aaeb16be3d01f4e5e8c5575",
        "e15502d3ff0ab31773ea9188a51cd0b137c36a5134180b27eb25ba219b5c9cd5",
        "4ed6b3b0cd83e7e67a2d2c9c5224cd3eba23a5e9197333d11ddac7a476f8fc4c",
        "f4b01b9388fab6c978ed99e063e51d72c0b9775691c8b878e21b0dfb36a50985")),
}


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def bragg(theta_deg, d):
    """Use the crystal angle (not the scattering angle), first diffraction order."""
    theta = np.asarray(theta_deg, dtype=float)
    require(np.isfinite(d) and d > 0 and np.all((theta > 0) & (theta <= 90)), "Bragg geometry")
    return HC / (2 * d * np.sin(np.deg2rad(theta)))


def inverse_bragg(energy_eV, d):
    energy = np.asarray(energy_eV, dtype=float)
    require(np.isfinite(d) and d > 0 and np.isfinite(energy).all()
            and np.all(energy >= HC / (2 * d)), "Bragg energy")
    return np.rad2deg(np.arcsin(HC / (2 * d * energy)))


@dataclass(frozen=True)
class Scan:
    command_deg: np.ndarray
    observed_deg: np.ndarray
    dwell_s: np.ndarray
    i0: np.ndarray
    it: np.ndarray
    iref: np.ndarray
    command_eV: np.ndarray
    energy_eV: np.ndarray
    mu: np.ndarray  # dimensionless log reading ratio, not an absolute coefficient
    foil_mu: np.ndarray
    duplicate_steps: int
    uid: str = ""
    product: str = ""
    date: str = ""
    elapsed_s: float = 0.
    offsets_s: tuple[float, ...] = ()
    cu_reported_eV: float = 0.


def prepare(rows, d):
    a = np.array(rows, dtype=float, copy=True)
    require(a.ndim == 2 and a.shape[1] == 6 and len(a) >= 2, "six columns required")
    require(np.isfinite(a).all() and np.all(a[:, 2:] > 0), "invalid dwell or detector reading")
    c, o, t, i0, it, iref = a.T
    command, energy = bragg(c, d), bragg(o, d)
    require(np.all(np.diff(command) >= 0) and np.all(np.diff(energy) >= 0), "reversed scan")
    repeats = int(np.all(np.diff(a[:, 3:], axis=0) == 0, axis=1).sum())
    return Scan(c, o, t, i0, it, iref, command, energy,
                np.log(i0 / it), np.log(it / iref), repeats)


def validate_columns(cols):
    require([v["name"] for v in cols] == ["deg", "obs_deg", "dwell", "I0", "I1", "I2(Ref)"],
            "wrong channel order")
    require([v["unit"] for v in cols] == ["deg", "deg", "sec", "count", "count", "count"],
            "wrong column units")
    for v in cols[:3]:
        require((v["type"], v["additional_data"]) == ("raw", "Uncalibrated"), "axis provenance")
    for v in cols[3:]:
        require((v["type"], v["additional_data"], v["detection"]) ==
                ("processed", "Offset subtracted", "transmission"), "unknown detector processing")


def validate_sample(sample, phase):
    require(sample["chemical_formula"] == "TiO2" and sample["supplier"] == "Koujundo"
            and sample["model_number"] == PHASES[phase].product, "incorrect product")
    require(sample["create_time"] == "2020-05-26"
            and sample["shape"] == {"type": "pellet", "size":
                                     {"type": "thickness", "value": .5, "unit": "mm"}}
            and sample["condition"]["temperature"] == {"value": 25, "unit": "℃"},
            "incorrect specimen geometry")


def _check_archive(raw, phase):
    src = PHASES[phase]
    for name, expected in zip(FILES, src.digests, strict=True):
        require(hashlib.sha256(raw[name]).hexdigest() == expected, f"changed file {name}")
    data = json.loads(raw["source_api.json"])["data"]
    attr = data["attributes"]
    require(data["id"] == src.uid and attr["doi"] == src.doi and
            any(t["title_type"] == "original" and t["title"].lower().endswith(f"({phase})")
                for t in attr["titles"]), "NIMS identity mismatch")
    meta = json.loads(raw["metadata.json"])
    name = meta["files"][0]["file"][0]["name"] + ".dat"
    catalog = {item["filename"]: item for item in attr["filesets"]}
    for local, remote in zip(FILES[:3], (name, *FILES[1:3]), strict=True):
        obj = catalog[remote]
        # MD5 is the fileset's own legacy integrity field. SHA-256 is pinned above.
        require(obj["size"] == len(raw[local]) and obj["md5"] ==
                hashlib.md5(raw[local], usedforsecurity=False).hexdigest(), "fileset mismatch")
    tsv = dict(line.split("\t", 1) for line in raw["primary.tsv"].decode().splitlines()
               if line.startswith("@sample@"))
    for key in ["supplier", "chemical_formula", "model_number", "create_time"]:
        require(tsv["@sample@" + key] == meta["sample"][key], "primary table mismatch")
    return meta


def _check_geometry(meta, phase):
    validate_sample(meta["sample"], phase)
    f = meta["files"][0]
    require((f["format"], f["headerlines"]) == (9809, 14), "unsupported acquisition format")
    validate_columns(f["columns"])
    require([v["reference_to_detector"] for v in f["columns"][3:]] == ["I0", "I1", "I2"],
            "ambiguous detector mapping")
    facility = meta["facility"]
    mono = meta["instrument"]["monochromator"]
    require((facility["name"], facility["beamline"], mono["type"], mono["scan_mode"]) ==
            ("Aichi SR", "BL5S1", "DCM", "Quick XAFS"), "beamline mismatch")
    require(mono["detail"] == {"crystal_material": "Si", "crystal_plane": "(111)",
                               "crystal_d": D, "crystal_d_unit": "A"}, "unexpected monochromator")
    ref = meta["reference"]
    require(ref["chemical_formula"] == "Ti" and ref["shape"] ==
            {"type": "foil", "size": {"type": "thickness", "value": 3, "unit": "μm"}},
            "unknown reference")
    measurement = meta["measurement"]
    require(measurement["edges"] == [{"element": "Ti", "edge": "K"}], "wrong edge")
    detectors = measurement["detectors"]
    require([p["hardware"]["type"] for p in detectors] == ["IC"] * 3 and
            [p["processing_lines"][0]["processors"][1]["unit_id"] for p in detectors] == [0, 1, 2],
            "check ion chambers and V/F channels")
    section = measurement["section"]
    require(section["data_points"] == 4632 and section["blocks"] == [
        {"start": 4665.33, "start_unit": "eV", "end": 6065.33, "end_unit": "eV",
         "delta": .30, "delta_unit": "eV", "dwell_time": .02, "dwell_time_unit": "s",
         "sampling_number": 4634}], "scan plan mismatch")
    time = measurement["measured_time"]
    start = datetime.fromisoformat(time["start_time"])
    sec = (datetime.fromisoformat(time["end_time"]) - start).total_seconds()
    require(start.date().isoformat() == PHASES[phase].date and sec > 0, "timestamp mismatch")
    cal = measurement["energy_calibration"]
    cu = re.fullmatch(r"Cu pre-edge peak apex calibrated to 12\.7183 deg \(([0-9.]+) eV\)",
                      cal["calibration_position"])
    require(cal["standard_sample"] == "Cu" and cu is not None, "calibration record")
    return sec, float(cu.group(1))


def load_scan(root: Path, phase: str) -> Scan:
    """root contains 源数据/. Retain all rows without shifting, fitting or resampling."""
    src = PHASES[phase]
    folder = Path(root) / "源数据/日本/nims_mdr_xdi" / src.uid
    raw = {name: (folder / name).read_bytes() for name in FILES}
    meta = _check_archive(raw, phase)
    elapsed, cu = _check_geometry(meta, phase)
    stream = io.StringIO(raw[FILES[0]].decode("ascii"))
    h = [stream.readline().split() for _ in range(14)]
    require(h[0] == ["9809", "AichiSR", "BL5S1"] and h[4][2:6] == ["Si(111)", "D=", str(D), "A"]
            and h[5] == ["BL5S1", "Transmission", "(", "2)", "Repetition=", "1", "Points=", "4632"]
            and h[9] == ["1", "4665.33", "6065.33", "0.30", "0.02", "4634"]
            and h[11] == ["Angle(c)", "Angle(o)", "time/s", "1", "2", "3"]
            and h[12] == ["Mode", "0", "0", "1", "2", "2"] and h[13][0] == "Offset",
            "9809 header mismatch")
    scan = prepare(np.loadtxt(stream), D)
    require(len(scan.i0) == 4632 and scan.dwell_s.sum() <= elapsed, "point or time discrepancy")
    return replace(scan, uid=src.uid, product=src.product, date=src.date, elapsed_s=elapsed,
                   offsets_s=tuple(map(float, h[13][-3:])), cu_reported_eV=cu)


def rounded(value):
    return round(float(value), 9)


def limits(values):
    return [rounded(values.min()), rounded(values.max())]


def summary(phase, s):
    src = PHASES[phase]
    e = s.energy_eV
    steps = np.diff(e)
    near = (e >= GRID[0]) & (e <= GRID[-1])
    require(near.any(), "no Ti K coverage")
    # Deliberate failure: XafsM2 offsets are per second and already subtracted.
    extra = np.column_stack((s.i0, s.it, s.iref)) - np.outer(s.dwell_s, s.offsets_s)
    require(np.all(extra > 0), "control would invalidate logarithms")
    wrong_mu = np.log(extra[:, 0] / extra[:, 1])
    wrong_ref = np.log(extra[:, 1] / extra[:, 2])
    return {
        "uid": s.uid, "product": s.product, "date": s.date, "doi": src.doi,
        "sha256": dict(zip(FILES, src.digests, strict=True)), "nims_fileset_checks": 3,
        "rows": len(e), "planned_minus_observed_rows": 4634 - len(e),
        "same_specimen_rescans": 0, "equal_adjacent_triplets": s.duplicate_steps,
        "repeated_observed_angles": int((steps == 0).sum()),
        "energy_eV": limits(e), "step_eV": limits(steps),
        "step_near_edge_median_eV": rounded(np.median(steps[near[:-1] & near[1:]])),
        "observed_minus_command_eV": limits(e - s.command_eV),
        "observed_minus_command_near_edge_median_eV": rounded(np.median((e - s.command_eV)[near])),
        "roundtrip_max_deg": float(np.abs(inverse_bragg(e, D) - s.observed_deg).max()),
        "dwell_s": limits(s.dwell_s), "integrated_s": rounded(s.dwell_s.sum()),
        "elapsed_s": s.elapsed_s, "elapsed_minus_integrated_s": rounded(s.elapsed_s - s.dwell_s.sum()),
        "negative_sample_log_rows": int((s.mu < 0).sum()),
        "negative_foil_log_rows": int((s.foil_mu < 0).sum()),
        "cu_reported_eV": s.cu_reported_eV,
        "cu_bragg_minus_reported_eV": rounded(bragg(12.7183, D) - s.cu_reported_eV),
        "controls": {
            "double_angle_near_edge_max_error_eV": rounded(abs(e[near] - bragg(2*s.observed_deg[near], D)).max()),
            "second_offset_sample_max_abs": rounded(abs(wrong_mu - s.mu).max()),
            "second_offset_foil_max_abs": rounded(abs(wrong_ref - s.foil_mu).max()),
        },
    }


def foil_grid(s):
    require(np.all(np.diff(s.energy_eV) > 0), "ambiguous repeated energy for interpolation")
    require(s.energy_eV[0] <= GRID[0] and s.energy_eV[-1] >= GRID[-1], "no extrapolation")
    return np.interp(GRID, s.energy_eV, s.foil_mu)


def report(root):
    scans = {phase: load_scan(root, phase) for phase in PHASES}
    pairs = {}
    for a, b in combinations(PHASES, 2):
        diff = foil_grid(scans[a]) - foil_grid(scans[b])
        pairs[a + "-" + b] = {
            "same_day": scans[a].date == scans[b].date,
            "mean_first_minus_second": rounded(diff.mean()), "mae": rounded(np.abs(diff).mean()),
            "centered_rms": rounded(np.std(diff, ddof=0)),
        }
    return {
        "schema": "aichi-ti-acquisition/v1",
        "facility": "Aichi SR BL5S1", "channel_state": "offset_subtracted",
        "angle": "observed_uncalibrated", "crystal_d_A": D, "bragg_order": 1,
        "pellet_mm": .5, "reference_Ti_um": 3, "planned_step_eV": .3, "planned_dwell_s": .02,
        "phase_evidence": "supplier_and_archive_label", "same_lot_xrd": False,
        "diluent": "BN", "diluent_mass_fraction": None,
        "pellet_source": "https://www.aichisr.jp/content/files/BL5S1/HX-XAFS_reference_sample_list.pdf#page=2",
        "absolute_calibration_verified": False, "fit_or_shift_applied": False,
        "samples": {key: summary(key, s) for key, s in scans.items()},
        "foil_grid_eV": {"start": 4936., "stop": 4996., "step": .5, "points": len(GRID)},
        "foil_log_differences": pairs,
    }


def verify(r):
    """Portable consistency checks only. Full file verification requires load_scan."""
    json.dumps(r, allow_nan=False)
    require(r["schema"] == "aichi-ti-acquisition/v1" and r["facility"] == "Aichi SR BL5S1"
            and r["channel_state"] == "offset_subtracted" and r["angle"] == "observed_uncalibrated"
            and r["crystal_d_A"] == D and r["bragg_order"] == 1 and r["pellet_mm"] == .5
            and r["reference_Ti_um"] == 3 and r["planned_step_eV"] == .3 and r["planned_dwell_s"] == .02
            and r["phase_evidence"] == "supplier_and_archive_label" and r["same_lot_xrd"] is False
            and r["diluent"] == "BN" and r["diluent_mass_fraction"] is None
            and r["absolute_calibration_verified"] is False and r["fit_or_shift_applied"] is False,
            "scope or geometry changed")
    require(set(r["samples"]) == set(PHASES), "incomplete samples")
    for phase, src in PHASES.items():
        s = r["samples"][phase]
        require((s["uid"], s["product"], s["date"], s["doi"]) ==
                (src.uid, src.product, src.date, src.doi) and s["sha256"] ==
                dict(zip(FILES, src.digests, strict=True)) and s["nims_fileset_checks"] == 3,
                "sample provenance changed")
        require(s["rows"] == 4632 and s["planned_minus_observed_rows"] == 2
                and s["same_specimen_rescans"] == 0 and s["equal_adjacent_triplets"] == 1
                and s["repeated_observed_angles"] == 0 and 0 <= s["roundtrip_max_deg"] < 1e-10,
                "scan status")
        require(s["energy_eV"][0] < GRID[0] < GRID[-1] < s["energy_eV"][1]
                and 0 < s["step_eV"][0] <= s["step_near_edge_median_eV"] <= s["step_eV"][1]
                and s["observed_minus_command_eV"][0] <= s["observed_minus_command_near_edge_median_eV"]
                <= s["observed_minus_command_eV"][1], "energy coverage")
        require(s["dwell_s"][0] == s["dwell_s"][1] > 0 and
                rounded(s["rows"] * s["dwell_s"][0]) == s["integrated_s"]
                and rounded(s["elapsed_s"] - s["integrated_s"]) == s["elapsed_minus_integrated_s"] >= 0,
                "time budget")
        require(all(0 < s[k] < s["rows"] for k in ("negative_sample_log_rows", "negative_foil_log_rows"))
                and rounded(bragg(12.7183, D) - s["cu_reported_eV"]) == s["cu_bragg_minus_reported_eV"]
                and s["controls"]["double_angle_near_edge_max_error_eV"] > 1000
                and s["controls"]["second_offset_sample_max_abs"] > 0
                and s["controls"]["second_offset_foil_max_abs"] > 0, "controls")
    require(r["foil_grid_eV"] == {"start": 4936., "stop": 4996., "step": .5, "points": 121}
            and len(r["foil_log_differences"]) == 3, "comparison grid")
    for a, b in combinations(PHASES, 2):
        pair = r["foil_log_differences"][a + "-" + b]
        mean = pair["mean_first_minus_second"]
        require(pair["same_day"] is (PHASES[a].date == PHASES[b].date)
                and pair["centered_rms"] >= 0 and abs(mean) <= pair["mae"] + 1e-8
                and pair["mae"] <= np.hypot(mean, pair["centered_rms"]) + 1e-8, "foil comparison")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--atlas-root", type=Path, help="directory containing 源数据/")
    mode.add_argument("--verify", type=Path, help="portable summary only")
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    if args.verify:
        if args.output:
            p.error("--verify does not write a report")
        verify(json.loads(args.verify.read_text(encoding="utf-8")))
        print("Aichi Ti summary consistent. Source files were not read.")
        return
    data = report(args.atlas_root)
    verify(data)
    payload = json.dumps(data, indent=2, ensure_ascii=False, allow_nan=False) + "\n"
    if args.output:
        args.output.write_text(payload, encoding="utf-8")
    else:
        print(payload, end="")


if __name__ == "__main__":
    main()
