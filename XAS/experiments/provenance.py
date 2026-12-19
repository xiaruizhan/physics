"""Verify two specific Fe-K XDI records without storing the upstream curves.

From XAS, pass --atlas-root <data-root> or --xasdb <experiment.xdi>, and
either --bmm <Fe-Wustite.xdi> or --fetch. Network access is opt-in.
Print an evidence summary to stdout. Do not change the atlas or its metadata.
"""
import argparse
import base64
from hashlib import sha256
import json
import math
from pathlib import Path
import sqlite3
import subprocess

REVISION = "7f5728eb2b59d98305e41a908d0791b0baeab869"
REPO = "NSLS2/bmm-standards"
PATH = "Data/Fe/Fe-Wustite.xdi"
API = f"https://api.github.com/repos/{REPO}/contents/{PATH}?ref={REVISION}"
LINK = f"https://github.com/{REPO}/blob/{REVISION}/{PATH}"
RECORD = "canada:Fe_id6cn8xf"
HASH_XASDB = "b5f8891fb903091801d4b00cb61accbd0355361ddbf2655e64366569a73f85a3"
HASH_BMM = "0cbbe430c28e3a8aa629718a0a80566426ca6c89f89bc97bec8d784ba9f6dee7"


def atlas_record(root):
    catalog = (root / "xas_atlas/.data/catalog.sqlite").resolve()
    db = sqlite3.connect(catalog.as_uri()+"?mode=ro&immutable=1", uri=True)
    try:
        [(metadata,)] = db.execute(
            "SELECT detail FROM pairs WHERE id=? AND edge='K' AND formula='FeO'",
            (RECORD,)).fetchall()
    finally:
        db.close()
    return root / json.loads(metadata)["record_dir"] / "experiment.xdi"


def fetch():
    body = subprocess.check_output(
        ["curl", "-fsSL", "--max-time", "45", "--retry", "2", API])
    record = json.loads(body)
    if record["path"] != PATH or record["encoding"] != "base64":
        raise ValueError("unexpected BMM source")
    return base64.b64decode(record["content"])


def parse(blob, digest, fields):
    if sha256(blob).hexdigest() != digest:
        raise ValueError("XDI bytes differ from the pinned snapshot")
    header, rows = {}, []
    for line in blob.decode("utf-8-sig").splitlines():
        if line.startswith("#"):
            key, sep, val = line[1:].partition(":")
            if sep:
                header[key.strip()] = val.strip()
        elif line.strip():
            row = [float(tok) for tok in line.split()]
            if len(row) != len(fields) or not all(map(math.isfinite, row)):
                raise ValueError("invalid row")
            rows.append(row)
    names = [header[f"Column.{i+1}"].split()[0] for i in range(len(fields))]
    if names != fields or len(rows) != 393:
        raise ValueError("XDI column or length mismatch")
    return header, dict(zip(names, zip(*rows, strict=True), strict=True))


def deviation(a, b):
    dif = [abs(x-y) for x, y in zip(a, b, strict=True)]
    return {"max_abs": max(dif), "mae": math.fsum(dif)/len(dif),
            "different_rows": sum(d != 0 for d in dif)}


def compare(xasdb, upstream):
    xh, x = parse(xasdb, HASH_XASDB, ["energy", "mu", "I0", "Itrans", "Irefer"])
    bh, b = parse(upstream, HASH_BMM, ["energy", "requested_energy", "measurement_time",
                                       "xmu", "I0", "It", "Ir"])
    pairs = (("energy", "energy"), ("I0", "I0"), ("Itrans", "It"), ("Irefer", "Ir"))
    channels = {f"{left} vs {right}": deviation(x[left], b[right]) for left, right in pairs}
    if any(c["different_rows"] for c in channels.values()):
        raise ValueError("channel match failed")
    if not (bh["Scan.start_time"].split("T")[0] == xh["Scan.start_time"]
            and xh["Sample.id"] == "6cn8xf"
            and bh["Element.reference_material"] == "Fe foil"):
        raise ValueError("metadata mismatch")
    ymin, ymax = min(b["xmu"]), max(b["xmu"])
    scaled = [(y-ymin)/(ymax-ymin) for y in b["xmu"]]
    optical = [math.log(i/t) for i, t in zip(b["I0"], b["It"], strict=True)]
    mu_diff = deviation(x["mu"], scaled)
    if mu_diff["max_abs"] > 1e-12:
        raise ValueError("inconsistent normalization")
    return {
        "scope": "Record linkage for XASDB 6cn8xf and one pinned BMM XDI file",
        "xasdb": {
            "record": RECORD, "sha256": HASH_XASDB, "source_doi": xh["Publication.DOI"],
            "date": xh["Scan.start_time"], "uid": xh.get("Scan.uid"),
            "sample_reference": xh["Sample.reference"] or None,
        },
        "bmm": {
            "source": LINK, "sha256": HASH_BMM, "uid": bh["Scan.uid"],
            "start_time_as_recorded": bh["Scan.start_time"],
            "reference_material": bh["Element.reference_material"],
            "author": bh["Scan.experimenters"], "monochromator": bh["Mono.name"],
            "reference_column": bh["Column.7"], "sample_preparation": bh["Sample.prep"],
        },
        "rows": len(b["energy"]), "pointwise": channels,
        "energy_vs_requested_eV": deviation(x["energy"], b["requested_energy"]),
        "xasdb_mu_vs_bmm_minmax_xmu": mu_diff,
        "bmm_xmu_vs_log_i0_over_it": deviation(b["xmu"], optical),
        "inference": "Same scan in two catalogs. Deduplicate. Irefer matches Ir from the Fe foil record.",
        "limits": "No independent evidence of absolute calibration, foil quality or sample stoichiometry.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    local = parser.add_mutually_exclusive_group(required=True)
    local.add_argument("--xasdb", type=Path)
    local.add_argument("--atlas-root", type=Path)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--bmm", type=Path)
    source.add_argument("--fetch", action="store_true")
    args = parser.parse_args()
    path = args.xasdb or atlas_record(args.atlas_root)
    result = compare(path.read_bytes(), fetch() if args.fetch else args.bmm.read_bytes())
    print(json.dumps(result, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
