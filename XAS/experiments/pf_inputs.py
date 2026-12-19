"""KEK-PF BL9C main-arm inputs. Prediction never decodes Nb transmitted readings.

Two public 9809 snapshots are identified by metadata, headers and previously
indexed SHA-256 values. No gain, offset or energy calibration is fitted here.
"""
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
from typing import NamedTuple

import numpy as np


class Record(NamedTuple):
    uid: str
    symbol: str
    thickness_um: int
    serial: int
    rows: int
    start_time: str
    end_time: str
    angles_deg: tuple[str, str]
    api: str
    primary: str
    header: str
    file: str


# Full-file identities are from the Atlas index. Only open_target checks the Nb
# file digest locally. The target's header and metadata have separate digests.
RECORDS = {
    3639: Record("8b783a48-5401-4572-a087-f183b1d5b57c", "Nb", 18, 15476, 4812,
                 "20:11:03", "20:14:04", ("6.06915", "5.53598"),
                 "679d8201429e6b3f5b61b10b28e55530e7529d979079339d530cc2b2bd4b7647",
                 "17710f3009f133d41db4c712c81b259a3d368354dd166b1e53362aa55cb13b07",
                 "acbe996964517fd1631c300121a650cf2622322854878f704c6fc10d905aa213",
                 "2550b21d4f0a60199c84f5c5e7536a53ae2dfbf7729d8f08f90b14df10a4f176"),
    3640: Record("e6781f7c-dd7c-4f26-ad2b-bd80ba682f63", "Zr", 10, 15477, 5348,
                 "20:16:11", "20:19:11", ("6.41345", "5.82182"),
                 "c6ff55ac58d36980bbcabf95338587f2fc0aa230311323a934dcc0c96a8fada1",
                 "1f1cd8cd1b79a3e80e20e5b2f652cc82790c74ae3b8eede3086410708089b649",
                 "0ad00225eb148281b5dcf9e8750809893a661d60d79d7cb6160e1238977d07ac",
                 "57cd135d49df4f8fb7bb9baf59e318f68698cbafb4390c8566ac87c8fc575371"),
}

D_ANGSTROM = 3.13551
HC_EV_ANGSTROM = 12398.41984332
DATE = "2018-05-30"


class Inputs(NamedTuple):
    zr_energy: np.ndarray
    zr_i0: np.ndarray
    zr_i1: np.ndarray
    nb_energy: np.ndarray
    nb_i0: np.ndarray


def _require(ok, reason):
    if not ok:
        raise ValueError(reason)


def _check(data, expected):
    _require(sha256(data).hexdigest() == expected, "PF snapshot fingerprint mismatch")
    return data


def _path(root, number):
    return Path(root) / "源数据/日本/nims_mdr_xdi" / RECORDS[number].uid / "spectrum_source.dat"


def _metadata(root, number):
    """Check only archive metadata, the primary TSV and listed file size."""
    rec = RECORDS[number]
    path = _path(root, number)
    api = json.loads(_check((path.parent / "source_api.json").read_bytes(), rec.api))["data"]
    primary = _check((path.parent / "primary.tsv").read_bytes(), rec.primary)
    info = dict(s.split("\t", 1) for s in primary.decode("utf-8").splitlines()[1:])
    attr = api["attributes"]
    _require(api["id"] == rec.uid and attr["doi"] == f"https://doi.org/10.48505/nims.{number}"
             and any(t["title"] == f"KEKPF-BL9C_{rec.serial}" for t in attr["titles"])
             and any(r["identifier"] == "https://creativecommons.org/licenses/by-nc-sa/4.0/"
                     for r in attr["rights"]), "incorrect PF archive or license")
    _require(any(f["filename"] == info["@local@xafs_filename_list_0"]
                 and f["size"] == path.stat().st_size for f in attr["filesets"]), "PF file identity")
    expected = {
        "@data_info@identifier@pid": f"KEKPF-BL9C_{rec.serial}",
        "@data_info@facility": "Photon Factory", "@data_info@class_name": "BL-9C",
        "@data_info@license@name": "CC BY-NC-SA", "@data_info@data_origin": "experiment",
        "@sample_0@chemical_formula": rec.symbol,
        "@sample_0@additional_data": f"foil t={rec.thickness_um}micron",
        "@measurement@method@detection": "Transmission",
        "@measurement@method@absorption_edge": rec.symbol + " K",
        "@measurement@scan_mode": "Quick Scan",
        "@measurement@date@start_time": f"{DATE} {rec.start_time}",
        "@measurement@date@end_time": f"{DATE} {rec.end_time}",
        "@instrument@monochrometor@net_plane": "Si(111)",
        "@instrument@monochrometor@distance": str(D_ANGSTROM),
        "@instrument@monochrometor@distance_unit": "A",
        "@instrument@xafs@I0@element_0@type": "Ionization Chamber",
        "@instrument@xafs@I1@element_0@type": "Ionization Chamber",
    }
    _require(all(info.get(k) == v for k, v in expected.items()), "inconsistent PF metadata")
    # All three section entries say 12.7185 degrees. They cannot define a scan.
    # Never use them, the nominal dwell, or a block row number as an energy axis.
    _require(all(info["@instrument@section_0@" + s + "_energy"] == "12.7185"
                 for s in ("start", "step", "end")), "review changed section metadata")


def _header(stream, number):
    rec = RECORDS[number]
    raw = b"".join(stream.readline() for _ in range(14))
    h = [s.split() for s in _check(raw, rec.header).decode("ascii").splitlines()]
    _require(h[0] == ["9809", "KEK-PF", "BL9C"]
             and h[1][-1] == f"Serial#KEKPF-BL9C_{rec.serial:06d}"
             and h[2] == [rec.symbol, "foil", f"{rec.thickness_um}micron"]
             and h[4][2:6] == ["Si(111)", "D=", str(D_ANGSTROM), "A"]
             and h[5] == ["BL9C", "Transmission(", "2)", "Repetition=", "0", "Points=", str(rec.rows)]
             and h[6][3] == "QXAFS(SYNC)"
             and h[9] == ["1", *rec.angles_deg, "***", "1.00", str(rec.rows)],
             "inconsistent PF header")
    _require(h[11] == ["Angle(c)", "Angle(o)", "time/s", "2", "3"]
             and h[12] == ["Mode", "0", "0", "1", "2"]
             and h[13] == ["Offset", "0", "0", ".00633", ".00690"], "unexpected PF channels")


def _predict_columns(stream, number):
    # Some PF text records terminate with a DOS end-of-file marker. usecols
    # intentionally does not convert the final field of any target row.
    _require(number in RECORDS, "undeclared PF record")
    cols = (1, 3) if number == 3639 else (1, 3, 4)
    return np.loadtxt(stream, usecols=cols, comments="\x1a", ndmin=2).T


def _energy(angles):
    _require(angles.ndim == 1 and angles.size > 1 and np.all((angles > 0) & (angles < 90)),
             "invalid PF observed angle")
    e = HC_EV_ANGSTROM / (2 * D_ANGSTROM * np.sin(np.deg2rad(angles)))
    # Preserve adjacent observations at exactly equal angles for downstream
    # grouping of Zr readings and native-row scoring of Nb.
    _require(np.isfinite(e).all() and np.all(np.diff(e) >= 0) and e[-1] > e[0],
             "constant or reversed PF energies")
    return e


def _valid_readings(v, n):
    _require(v.shape == (n,) and np.isfinite(v).all() and np.all(v > 0),
             "missing, nonpositive or invalid PF readings")


def _read(root, number):
    rec = RECORDS[number]
    path = _path(root, number)
    stream = (path.open("rb") if number == 3639 else
              BytesIO(_check(path.read_bytes(), rec.file)))
    with stream:
        _header(stream, number)
        angle, *chambers = _predict_columns(stream, number)
    _require(angle.shape == (rec.rows,), "PF point count mismatch")
    for v in chambers:
        _valid_readings(v, rec.rows)
    return _energy(angle), *chambers


def load_inputs(root: Path) -> Inputs:
    """Observed-angle energies (eV), stored I0 and comparison-foil I1, no shifts."""
    for number in RECORDS:
        _metadata(root, number)
    return Inputs(*_read(root, 3640), *_read(root, 3639))


def manifest(d: Inputs):
    """Public identities and commitments only. No original data arrays."""
    return {
        "source_records": {
            str(number): {
                "uid": r.uid, "doi": f"https://doi.org/10.48505/nims.{number}",
                "element": r.symbol, "thickness_um": r.thickness_um, "rows": r.rows,
                "start_time": f"{DATE} {r.start_time}", "archived_file_sha256": r.file,
                "primary_sha256": r.primary, "api_sha256": r.api, "header_sha256": r.header,
            } for number, r in RECORDS.items()
        },
        "predictor_sha256": {
            key: sha256(np.asarray(a, dtype="<f8").tobytes()).hexdigest() for key, a in d._asdict().items()
        },
        "facility": "KEK-PF BL9C", "license": "CC BY-NC-SA 4.0", "geometry": "main-arm transmission",
        "angle_source": "Angle(o)", "d_A": D_ANGSTROM, "section_angle_conflict": True,
        "offset_subtraction": "unknown", "reading_unit": "unknown", "verified_response": False,
    }


def open_target(root: Path) -> np.ndarray:
    """Use ONLY after checking the independently archived packet and input manifest."""
    _metadata(root, 3639)
    rec = RECORDS[3639]
    stream = BytesIO(_check(_path(root, 3639).read_bytes(), rec.file))
    _header(stream, 3639)
    i1 = np.loadtxt(stream, usecols=(4,), comments="\x1a", ndmin=1)
    _valid_readings(i1, rec.rows)
    return i1
