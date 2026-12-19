"""Predeclared two-stage Zr foil test. No automatic reveal, no target fitting.

The target is the last column of 3951. The candidate empty reference path
is the *reference arm* of 3950, whose upstream path contains a metal foil.
"""
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
from typing import NamedTuple

import numpy as np
from numpy.polynomial.chebyshev import Chebyshev

from src.hydrogen import HARTREE_TO_EV
from src import rel_atom, spinor

VERSION = "aichi-zr/1"
N_ROWS = 4245
EDGE = 17997.6
WINDOWS = {"near_edge": (EDGE - 50, EDGE + 100), "far_edge": (EDGE + 900, EDGE + 1000)}
DENSITY = 6.506
MOLAR_MASS = 91.222
THICKNESS_UM = 20.
AVOGADRO = 6.02214076e23
SI_D_A = 3.13553
HC_EV_A = 12398.41984332
K = "1s1/2"


class Record(NamedTuple):
    uid: str
    metadata: str
    api: str
    header: str
    file: str


# Stored digests predate this calculation. The 3951 file digest below is
# deliberately NOT recomputed until the authorized reveal.
RECORDS = {
    3950: Record("fc4fa43d-6bd1-45b9-b783-264e62f1923d",
                 "67b45ca5fa078bd25735faf5d0f9f0228e88012ad2e4a96928ede9e2f7766207",
                 "f8de367494870288b95ad18cc6dde9c1d395eb7b6a0761249d6289fd302afcd7",
                 "12efe6abbeaf9c54039904ef691996e545ef6481598dc2d7abb8d48abfdc49b4",
                 "749a83b7763923ac30f7e25c5527711e574bb2ad4d42e0f64b3b6acc8c50c845"),
    3951: Record("edad880c-c8ad-4615-b5ba-ff77eb528623",
                 "2c514db2bf452b60bbc8f4e03adc26d8b2d82b3f6c08746053a8f90f322d1b73",
                 "389a1e49ee18ba94f3c323d5e59f742e281cc9710836f4b302647269563c72b1",
                 "1b1200353ad6adcda85554aa98d30ceeb8949d131e25bafbe7b20217efccc7a9",
                 "cf1f7b301fe25d15996d0d7525149d249654b604d52d519c28751458fb339353"),
}


class Inputs(NamedTuple):
    blank_energy: np.ndarray
    blank_i1: np.ndarray
    blank_i2: np.ndarray
    energy: np.ndarray
    i1: np.ndarray


def canonical(obj):
    """The SHA-256 is over exactly these bytes, with no trailing newline."""
    return json.dumps(obj, ensure_ascii=False, sort_keys=True, allow_nan=False,
                      separators=(",", ":")).encode("utf-8")


def _require(ok, reason):
    if not ok:
        raise ValueError(reason)


def _check(raw, digest):
    _require(sha256(raw).hexdigest() == digest, "source fingerprint changed")
    return raw


def _data_path(root, number):
    return Path(root) / "源数据/日本/nims_mdr_xdi" / RECORDS[number].uid / "spectrum_source.dat"


def _metadata(root, number):
    rec = RECORDS[number]
    path = _data_path(root, number)
    meta = json.loads(_check((path.parent / "metadata.json").read_bytes(), rec.metadata))
    data = json.loads(_check((path.parent / "source_api.json").read_bytes(), rec.api))["data"]
    attr = data["attributes"]
    f = meta["files"][0]
    _require(data["id"] == rec.uid and attr["doi"] == f"https://doi.org/10.48505/nims.{number}"
             and meta["data_info"]["access_rights"] == "open", "NIMS identity")
    _require(any(a["filename"] == f["file"][0]["name"] + ".dat" and a["size"] == path.stat().st_size
                 for a in attr["filesets"]), "file size or source name")
    _require(f["headerlines"] == 14 and f["format"] == 9809
             and [c["name"] for c in f["columns"]] == ["deg", "obs_deg", "dwell", "I0", "I1", "I2(Ref)"]
             and f["columns"][1]["unit"] == "deg"
             and all((c["unit"], c["type"], c["detection"], c["additional_data"]) ==
                     ("count", "processed", "transmission", "Offset subtracted") for c in f["columns"][3:]),
             "column provenance")
    _require(meta["measurement"]["edges"] == [{"element": "Zr", "edge": "K"}]
             and meta["measurement"]["section"]["data_points"] == N_ROWS
             and meta["facility"]["beamline"] == "BL5S1"
             and meta["instrument"]["monochromator"]["detail"] == {
                 "crystal_d": SI_D_A, "crystal_d_unit": "A",
                 "crystal_material": "Si", "crystal_plane": "(111)"}, "acquisition geometry")
    sample, ref = meta["sample"], meta["reference"]
    foil = sample if number == 3950 else ref
    _require(foil["chemical_formula"] == "Zr" and foil["shape"] == {
        "type": "foil", "size": {"type": "thickness", "value": THICKNESS_UM, "unit": "μm"}},
        "wrong reference thickness or material")
    if number == 3950:
        _require(ref["chemical_formula"] is None and ref["shape"]["type"] is None
                 and ref["shape"]["size"]["value"] is None, "candidate blank changed")
    else:
        _require(sample["chemical_formula"] == "ZrO2", "target changed")
    return meta


def _predict_columns(stream, number):
    """Called after the header. Never ask the parser for the target's final column."""
    _require(number in RECORDS, "unregistered scan")
    usecols = (1, 4) if number == 3951 else (1, 4, 5)
    return np.loadtxt(stream, usecols=usecols, comments=None, ndmin=2)


def _read(root, number):
    path = _data_path(root, number)
    rec = RECORDS[number]
    # The target passes directly from the file stream to the restricted parser.
    stream = (path.open("rb") if number == 3951 else
              BytesIO(_check(path.read_bytes(), rec.file)))
    with stream:
        header = _check(b"".join(stream.readline() for _ in range(14)), rec.header)
        _require(header.splitlines()[13].split() == [
            b"Offset", b"0", b"0", b"4289.300", b"9161.100", b"8836.300"], "offset metadata")
        cols = _predict_columns(stream, number)
    _require(len(cols) == N_ROWS and np.all((cols[:, 0] > 0) & (cols[:, 0] < 90)),
             "invalid row count or angle")
    cols[:, 0] = HC_EV_A / (2 * SI_D_A * np.sin(np.deg2rad(cols[:, 0])))
    return cols.T


def _inputs(root):
    b = _metadata(root, 3950)
    s = _metadata(root, 3951)
    _require(b["instrument"] == s["instrument"]
             and b["measurement"]["detectors"] == s["measurement"]["detectors"]
             and b["measurement"]["section"] == s["measurement"]["section"], "different acquisition settings")
    return Inputs(*_read(root, 3950), *_read(root, 3951))


def select(energy):
    return {name: (energy >= lo) & (energy < hi) for name, (lo, hi) in WINDOWS.items()}


def _validate(d):
    for v in d:
        _require(v.ndim == 1 and v.size > 1 and np.all(np.isfinite(v)) and np.all(v > 0),
                 "nonpositive or invalid acquisition values")
    _require(d.blank_i1.shape == d.blank_i2.shape == d.blank_energy.shape
             and d.i1.shape == d.energy.shape, "mismatched channels")
    for x in (d.blank_energy, d.energy):
        _require(np.all(np.diff(x) > 0), "duplicate or reversed energy")
        for lo, hi in WINDOWS.values():
            _require(x[0] <= lo and hi <= x[-1], "incomplete window coverage")
        _require(all(m.any() for m in select(x).values()), "empty window")


def transmission(sigma_Mb):
    sigma = np.asarray(sigma_Mb, dtype=float)
    _require(np.isfinite(sigma).all() and np.all(sigma >= 0), "invalid cross section")
    column = AVOGADRO * DENSITY * THICKNESS_UM * 1.e-4 / MOLAR_MASS
    return np.exp(-column * sigma * 1.e-18)


def _interpolate(fn, window, x):
    """Interpolate the smooth sum of non-K shells only, separately in each window."""
    lo, hi = window
    _require(np.all((x >= lo) & (x <= hi)), "outside non-K interpolation support")
    nodes = .5 * (lo + hi) + .5 * (hi - lo) * np.cos(np.pi * (np.arange(8) + .5) / 8)
    values = fn(nodes)
    _require(np.all(values > 0) and np.isfinite(values).all(), "invalid non-K samples")
    curve = Chebyshev.fit(nodes, values, 7, domain=window)
    check = np.linspace(lo, hi, 11)
    truth = fn(check)
    _require(np.all(truth > 0) and np.isfinite(truth).all(), "invalid non-K check")
    err = float(np.max(np.abs(curve(check) / truth - 1)))
    pred = curve(x)
    _require(err < 1.e-4 and np.all(pred > 0) and np.isfinite(pred).all(),
             "non-K interpolation rejected")
    return pred, err


def _threshold():
    deltas = {}
    for n in (2400, 4800):
        a = rel_atom.solve(40, intervals=n, tol=1.e-10)
        ion = rel_atom.solve(40, intervals=n, core_hole=1., tol=1.e-10)
        for state, count in ((a, 40), (ion, 39)):
            _require(state.converged and state.Z == 40
                     and abs(sum(state.occupations.values()) - count) < 1.e-10
                     and abs(state.charges.sum() - count) < 1.e-7, "invalid self-consistent atom")
        deltas[str(n)] = float((ion.total_energy - a.total_energy) * HARTREE_TO_EV)
        if n == 2400:
            neutral = a
    threshold = (4 * deltas["4800"] - deltas["2400"]) / 3
    _require(np.isfinite(threshold) and threshold > 0, "invalid K threshold")
    return neutral, threshold, deltas


def _cross_sections(energies):
    atom, threshold, deltas = _threshold()
    outer = set(atom.occupations) - {K}
    _require(outer and atom.occupations[K] == 2.
             and all(0 < -atom.eigenvalues[k] * HARTREE_TO_EV < WINDOWS["near_edge"][0] for k in outer),
             "non-K threshold in interpolation region")
    sections, errors = {}, {}
    with spinor.build_kernel() as lib:
        def background(x):
            shells = spinor.outer_shells(lib, atom, x)
            _require(set(shells) == outer and all(np.isfinite(v).all() and np.all(v >= 0)
                                                    for v in shells.values()), "missing or invalid shell")
            return sum(shells.values())

        for name, energy in energies.items():
            other, errors[name] = _interpolate(background, WINDOWS[name], energy)
            k = spinor.partial(lib, atom, K, energy, threshold)
            _require(np.isfinite(k).all() and np.all(k >= 0) and np.all(k[energy <= threshold] == 0),
                     "invalid K channel")
            sections[name] = k + other
    return sections, {
        "delta_scf_grid_eV": deltas, "delta_scf_eV": threshold,
        "non_K_interpolation_max_relative_error": errors,
        "occupied_subshells": sorted(atom.occupations),
    }


def _manifest(d):
    # All authorized columns (including rows outside the windows) are committed.
    digests = {name: sha256(np.asarray(v, dtype="<f8").tobytes()).hexdigest()
               for name, v in d._asdict().items()}
    return {
        "version": VERSION, "candidate": RECORDS[3950].uid, "target": RECORDS[3951].uid,
        "archived_file_sha256": {str(k): v.file for k, v in RECORDS.items()},
        "predictor_sha256": digests, "edge_for_windows_eV": EDGE,
        "windows_eV_left_closed": {k: list(v) for k, v in WINDOWS.items()},
        "density_g_cm3": DENSITY, "thickness_um": THICKNESS_UM, "molar_mass_g_mol": MOLAR_MASS,
        "model": "Zr neutral-field RLDA E1, charged K threshold, all occupied subshells",
        "verified_blank": False, "known_illumination": False, "fit_to_experiment": False,
        "eligible_for_material_ranking": False,
    }


def _positive(v):
    return np.isfinite(v).all() and np.all(v > 0)


def predict(root: Path):
    """Return (private packet, public summary). Keep the packet out of version control."""
    d = _inputs(root)
    _validate(d)
    masks = select(d.energy)
    energies = {key: d.energy[mask] for key, mask in masks.items()}
    sigma, diagnostics = _cross_sections(energies)
    rows = {}
    for key, mask in masks.items():
        x = energies[key]
        blank = np.interp(x, d.blank_energy, d.blank_i2 / d.blank_i1, left=np.nan, right=np.nan)
        _require(_positive(blank) and sigma[key].shape == x.shape, "invalid throughput or cross section")
        pred = d.i1[mask] * blank * transmission(sigma[key])
        _require(_positive(pred), "invalid prediction")
        rows[key] = {"row_index": np.flatnonzero(mask).tolist(), "energy_eV": x.tolist(),
                     "predicted_I2": pred.tolist()}
    info = dict(_manifest(d), physics=diagnostics)
    packet = dict(info, predictions=rows)
    summary = dict(info, packet_sha256=sha256(canonical(packet)).hexdigest(), stage="prediction",
                   rows={k: int(m.sum()) for k, m in masks.items()})
    return packet, summary


def _open_target(root):
    """Only reveal calls this function. Check and parse exactly the same bytes."""
    raw = _check(_data_path(root, 3951).read_bytes(), RECORDS[3951].file)
    return np.loadtxt(BytesIO(raw), skiprows=14, comments=None, usecols=(5,), ndmin=1)


def _check_packet(packet, d):
    _validate(d)
    manifest = _manifest(d)
    _require(set(packet) == set(manifest) | {"physics", "predictions"}
             and all(packet.get(k) == v for k, v in manifest.items()), "changed inputs or scope")
    masks = select(d.energy)
    rows = packet["predictions"]
    _require(set(rows) == set(masks), "missing window")
    for key, mask in masks.items():
        v = rows[key]
        _require(set(v) == {"row_index", "energy_eV", "predicted_I2"}
                 and v["row_index"] == np.flatnonzero(mask).tolist()
                 and v["energy_eV"] == d.energy[mask].tolist(), "row or energy substitution")
        pred = np.asarray(v["predicted_I2"], dtype=float)
        _require(pred.shape == d.energy[mask].shape and _positive(pred), "invalid prediction vector")
    return masks


def reveal(root: Path, packet, *, expected_sha256: str, local_points: Path | None = None):
    """Score the already archived bytes. No atom solve, re-prediction or refitting.

    expected_sha256 must come from an independent pre-reveal archive. Providing
    a freshly recomputed digest would not establish the order of events.
    """
    _require(sha256(canonical(packet)).hexdigest() == expected_sha256, "packet digest mismatch")
    if local_points is not None:
        path = Path(local_points).resolve()
        _require(not path.is_relative_to(Path(__file__).resolve().parents[2])
                 and path.parent.is_dir() and not path.exists(), "use a new path outside the repository")
    d = _inputs(root)
    masks = _check_packet(packet, d)
    observed = _open_target(root)
    _require(observed.shape == d.energy.shape and _positive(observed), "invalid target observations")
    windows, private = {}, {}
    for key, mask in masks.items():
        row = packet["predictions"][key]
        target = observed[mask]
        err = np.asarray(row["predicted_I2"]) / target - 1.
        _require(np.isfinite(err).all(), "invalid relative error")
        windows[key] = {
            "rows": int(mask.sum()), "mean_absolute_relative_error": float(np.abs(err).mean()),
            "signed_mean_relative_error": float(err.mean()),
        }
        private[key] = dict(row, observed_I2=target.tolist())
    if local_points is not None:
        with path.open("xb") as f:
            f.write(canonical(private))
    return dict(_manifest(d), physics=packet["physics"], stage="reveal",
                packet_sha256=expected_sha256, windows=windows)
