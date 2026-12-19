"""Curatorial rejection test on the 38 previously inspected BMM Fe K files."""
import argparse
from collections import Counter
from contextlib import closing
from hashlib import sha256
import gzip
import json
from pathlib import Path
import re
import sqlite3
import zipfile

from . import currents_check as bmm
from src import atlas, candidates, eligibility as gate

INDEX = "d07e9eb23e12996b8a3f7dbc62d183738d1d715719d776be2e82f67301a84f9c"
# Identifies the public input metadata and library only. It excludes every
# decision and reason so the acceptance checks still have to be recomputed.
EVIDENCE = "6e83d5e7081a07463ff6251d4d6b344b9781659f5c1ef41bdb1163e6d610a4f1"
PREFIX = "external_nist_bmm_pool_v01:nist_bmm:Fe/"
META = dict(version="Fe-K-eligibility/1", scope="retrospective_metadata_counterexamples",
            bmm_commit=bmm.VERSION, atlas_sha256=INDEX,
            independent_structure_verified=False, eligible_for_ranking=False,
            used_spectral_fit=False, accepted_assignments=0)
FIELDS = {"uid","catalog_id","bmm_id","sample","source_formula","catalog_formula",
          "source_sha256","catalog_sha256","signal_sha256","reference",
          "candidates","assessment"}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(value):
    return type(value) is str and re.fullmatch("[0-9a-f]{64}",value) is not None


def library(root, keys):
    """Read synthetic spectra only, without opening any other experimental file."""
    uri = (root/"xas_atlas/.data/mp.sqlite").resolve().as_uri()+"?mode=ro&immutable=1"
    with closing(sqlite3.connect(uri,uri=True)) as db:
        crc = dict(db.execute("select member,crc from archive_members"))
        query = ("select material,id,formula,locator from spectra where kind='simulation' "
                 "and technique='XANES' and edge='K' and absorber='Fe' and status='curve'")
        batches = {}
        for task,ident,formula,locator in db.execute(query):
            if "mp-"+task not in keys:
                continue
            loc = json.loads(locator)
            require(ident==f"mp:{task}-XANES-Fe-K" and loc["type"]=="archive",
                    "wrong simulation index")
            batches.setdefault(loc["member"],[]).append((task,formula,loc["line"]))
        suggestions = dict(db.execute("select formula,count(*) from spectra where kind='simulation' "
                           "and technique='XANES' and edge='K' and absorber='Fe' and status='curve' "
                           "and formula in ('FeHO2','Fe2O3','Fe3O4','Fe') group by formula"))
    found = {}
    with zipfile.ZipFile(root/"mp-xas.zip") as z:
        for member,items in sorted(batches.items()):
            require(z.getinfo(member).CRC==crc[member], "simulation archive version changed")
            lines = gzip.decompress(z.read(member)).splitlines()
            for task,formula,i in items:
                mid = "mp-"+task
                require(0<=i<len(lines) and mid not in found, "duplicate simulation")
                data = json.loads(lines[i])
                candidates.archive_identity(data,(task,"Fe","K"))
                require(data["formula_pretty"]==formula,"simulation formula mismatch")
                xy = data["spectrum"]
                found[mid] = dict(formula=formula,digest=candidates.fingerprint(xy["x"],xy["y"]))
    return dict(sorted(found.items())), suggestions


def counts(scans,bank):
    flags = Counter(r for s in scans for r in s["assessment"]["reasons"])
    unique = gate.groups([row for s in scans for row in (
        (s["bmm_id"],s["uid"],s["signal_sha256"]),(s["catalog_id"],"",s["signal_sha256"]))])
    require(all(len(group)==2 for group in unique),"ambiguous alias or duplicate UID")
    return dict(atlas_records=2*len(scans),unique_scans=len(unique),
                with_foil_reference=sum(s["reference"]=="Fe foil" for s in scans),
                candidate_ids=len({k for s in scans for k in s["candidates"]}),
                spectra_found=len(bank), without_candidates=flags["no_candidates"],
                reason_counts=dict(sorted(flags.items())),
                decisions=dict(sorted(Counter(s["assessment"]["decision"] for s in scans).items())))


def run(root,index):
    root = Path(root)
    raw = Path(index).read_bytes()
    require(sha256(raw).hexdigest()==INDEX,"different Atlas snapshot")
    collection = root/bmm.FOLDER/("NSLS2-bmm-standards-"+bmm.VERSION[:7])/"Data/Fe"
    files = sorted(collection.glob("*.xdi"))
    require(len(files)==38,"use precisely the opened BMM set")
    keys = {PREFIX+p.name for p in files}
    originals = {d["id"]:d for d in map(json.loads,raw.splitlines()) if d["id"] in keys}
    require(set(originals)==keys,"missing BMM metadata")
    signals = {d["signal_sha256"] for d in originals.values()}
    listed = [d for d in map(json.loads,raw.splitlines()) if d["id"].startswith("canada:Fe_id")
              and d["edge"]=="K" and d.get("signal_sha256") in signals]
    aliases = {r["signal_sha256"]:r for r in listed}
    require(len(aliases)==len(listed)==len(files),"not one-to-one within opened set")
    rows = []
    for path in files:
        data = path.read_bytes()
        source = originals[PREFIX+path.name]
        require(sha256(data).hexdigest()==source["sha256"],"different BMM original")
        text = data.decode("utf-8-sig")
        meta = {line[1:].split(":",1)[0].strip().lower():line.split(":",1)[1].strip()
                for line in text.splitlines() if line.startswith("#") and ":" in line}
        info = atlas.parse_xdi(text)
        require(meta["element.symbol"]=="Fe" and meta["element.edge"]=="K"
                and meta["sample.name"]==source["formula"] and info["scan_uid"]
                and all(info[k]==source[k] for k in ("scan_uid","reference","signal_sha256","labels")),
                "source identity or fingerprint mismatch")
        rec = aliases[info["signal_sha256"]]
        require(rec["facility"]==source["facility"]=="NSLS-II" and rec["absorber"]=="Fe"
                and rec["quality"]=="detector_channels" and rec["channel"]=="transmission"
                and rec["points"]==info["points"] and rec["start"]==info["start"][:10],
                "alias mismatch")
        rows.append(dict(uid=info["scan_uid"],catalog_id=rec["id"],bmm_id=source["id"],
                         sample=path.stem,source_formula=source["formula"],catalog_formula=rec["formula"],
                         source_sha256=source["sha256"],catalog_sha256=rec["sha256"],
                         signal_sha256=info["signal_sha256"],reference=info["reference"] or None,
                         candidates=rec["candidates"]))
    bank,extra = library(root,{k for row in rows for k in row["candidates"]})
    for row in rows:
        row["assessment"]=gate.assess(row["source_formula"],row["catalog_formula"],
                                     "Fe",row["candidates"],bank)
    report = dict(META,counts=counts(rows,bank),library=bank,scans=rows,
                  alternative_formula_index_only=extra)
    verify(report)
    return report


def verify(report):
    require(set(report)==set(META)|{"counts","scans","library","alternative_formula_index_only"}
            and all(report[k]==v and type(report[k])==type(v) for k,v in META.items()),
            "inadmissible report scope")
    rows,bank = report["scans"],report["library"]
    require(len(rows)==38 and len({r["uid"] for r in rows})==38,"duplicate or missing UID")
    require(report["alternative_formula_index_only"]=={"FeHO2":12,"Fe2O3":5,"Fe3O4":7,"Fe":4},
            "wrong composition-only diagnostic")
    for key,item in bank.items():
        require(re.fullmatch("mp-[a-z]+",key) and set(item)=={"formula","digest"}
                and digest(item["digest"]) and item["formula"],"invalid theoretical evidence")
    for r in rows:
        require(set(r)==FIELDS and re.fullmatch("canada:Fe_id[a-z0-9]+",r["catalog_id"])
                and r["bmm_id"]==PREFIX+r["sample"]+".xdi" and "/" not in r["sample"]
                and re.fullmatch("[a-f0-9-]{36}",r["uid"]) and r["reference"] in {None,"Fe foil"}
                and all(digest(r[k]) for k in ("source_sha256","catalog_sha256","signal_sha256"))
                and all(re.fullmatch("mp-[a-z]+",mid) for mid in r["candidates"]),
                "invalid scan metadata")
        expected = gate.assess(r["source_formula"],r["catalog_formula"],"Fe",r["candidates"],bank)
        require(expected==r["assessment"],"unreproducible acceptance or rejection")
    source = dict(scans=[{k:v for k,v in row.items() if k!="assessment"} for row in rows],
                  library=bank)
    payload = json.dumps(source,sort_keys=True,separators=(",",":"),allow_nan=False).encode()
    require(sha256(payload).hexdigest()==EVIDENCE,"different frozen input metadata")
    require(set(bank)<={k for r in rows for k in r["candidates"]}
            and len(bank)==15 and report["counts"]==counts(rows,bank),
            "inconsistent evidence counts")
    return True


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--atlas-root",required=True,type=Path)
    cli.add_argument("--index",required=True,type=Path)
    args=cli.parse_args()
    print(json.dumps(run(args.atlas_root,args.index),indent=2,allow_nan=False))
