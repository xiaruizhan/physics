"""Aggregate XAS Atlas metadata. Build once with --data ROOT, then serve without Atlas.

No sample IDs, source paths, spectra, structure coordinates, or split assignments
are permitted in the public index. Each cell is a nominal formula × absorber ×
edge. Matching a formula does not establish a structural or experimental pair.
"""
from collections import Counter, defaultdict
from contextlib import closing
from functools import lru_cache
from pathlib import Path
import hashlib
import json
import math
import re
import sqlite3
import tarfile

INDEX = Path(__file__).resolve().parents[1] / "catalog/index"
ELEMENTS = frozenset("""
H He Li Be B C N O F Ne Na Mg Al Si P S Cl Ar K Ca Sc Ti V Cr Mn Fe Co Ni Cu Zn Ga Ge As Se Br Kr
Rb Sr Y Zr Nb Mo Tc Ru Rh Pd Ag Cd In Sn Sb Te I Xe Cs Ba La Ce Pr Nd Pm Sm Eu Gd Tb Dy Ho Er Tm Yb
Lu Hf Ta W Re Os Ir Pt Au Hg Tl Pb Bi Po At Rn Fr Ra Ac Th Pa U Np Pu Am Cm Bk Cf Es Fm Md No Lr Rf
Db Sg Bh Hs Mt Ds Rg Cn Nh Fl Mc Lv Ts Og
""".split())
EDGES = ("K", "L1", "L2", "L3", "L2,3", "L", "M1", "M2", "M3", "M4", "M5")
COLUMNS = "channel mp experiment simulation pairs confirmed variants metadata review eels derived".split()
FIELDS = COLUMNS[1:]
KINDS = "experiment simulation both pairs confirmed variants unknown metadata review mp eels derived".split()
TOKEN = re.compile(r"[A-Z][a-z]?|[0-9]+(?:\.[0-9]+)?|[()]")
SUBS = str.maketrans("₀₁₂₃₄₅₆₇₈₉", "0123456789")
MOLECULES = "external_zenodo_molecular_xanes_pool_v01"
L_XAS = "external_figshare_l_xas_pool_v01"
NB_OXIDE = "external_zenodo_nboxide_pool_v01"
LIMIT = 850_000


def check(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    with path.open("rb") as inp:
        return hashlib.file_digest(inp, "sha256").hexdigest()


def db(root, name):
    uri = (root / "xas_atlas/.data" / (name + ".sqlite")).resolve().as_uri()
    con = sqlite3.connect(uri + "?mode=ro&immutable=1", uri=True)
    con.execute("PRAGMA query_only=ON")
    con.execute("PRAGMA temp_store=MEMORY")
    return closing(con)


@lru_cache(maxsize=100000)
def composition(formula):
    """Accept only a narrow grammar. Reject IDs, notes, charges and unbalanced groups."""
    if not formula or len(formula) > 96 or not formula[0].isupper() and formula[0] != "(":
        return None
    if "·" in formula:
        head, *adducts = formula.split("·")
        first = composition(head)
        if not first:
            return None
        atoms = first.copy()
        for adduct in adducts:
            match = re.fullmatch(r"(\d{1,3}(?:\.\d{1,3})?)?([A-Z].*)", adduct)
            if not match:
                return None
            coefficient = float(match[1] or 1)
            other = composition(match[2])
            if not other or not coefficient:
                return None
            for k, n in other.items():
                atoms[k] += n * coefficient
        return atoms
    tokens = TOKEN.findall(formula)
    if "".join(tokens) != formula:
        return None
    stack = [Counter()]
    i = 0
    while i < len(tokens):
        part = tokens[i]
        i += 1
        if part == "(":
            stack.append(Counter())
            continue
        if part == ")" and len(stack) > 1 and stack[-1]:
            atoms = stack.pop()
        elif part in ELEMENTS:
            atoms = {part: 1}
        else:
            return None
        coefficient = 1
        if i < len(tokens) and tokens[i][0].isdigit():
            coefficient = float(tokens[i])
            if coefficient <= 0 or coefficient >= 1e5:
                return None
            i += 1
        for element, count in atoms.items():
            stack[-1][element] += count * coefficient
    return stack[0] if len(stack) == 1 and stack[0] else None


def nominal(value):
    # An oxidation state like Cu(II)O must not be interpreted as iodide.
    value = (value or "").strip().translate(SUBS)
    value = re.sub(r"(?<=[a-zA-Z0-9])\((?:I{1,3}|IV|VI{0,3}|IX|X)\)(?=[A-Z])", "", value)
    value = re.sub(r"^[αβγδε]-", "", value)
    value = re.sub(r"^([A-Z][a-z]?) (?:metal|foil)$", r"\1", value)
    value = re.sub(r"[_ ](\d*(?:\.\d+)?)(?:H2O|\(H2O\))$", r"·\1H2O", value)
    if not value or len(value) > 96 or value[0].isdigit():
        return ""
    return value if composition(value) else ""


def channel(element, edge):
    name = (edge or "").strip().upper()
    name = {"L23": "L2,3", "L2/L3": "L2,3"}.get(name, name)
    return element if element in ELEMENTS else "", name if name in EDGES else ""


def reduced_key(counts):
    divisor = math.gcd(*map(int, counts.values()))
    return tuple(sorted((k, int(v) // divisor) for k, v in counts.items()))


def from_sites(sites, known):
    atoms = Counter()
    for site in sites:
        species = site.get("species", [])
        if len(species) != 1 or species[0].get("occu") != 1:
            return ""
        element = species[0].get("element")
        if element not in ELEMENTS:
            return ""
        atoms[element] += 1
    if not atoms:
        return ""
    key = reduced_key(atoms)
    if len(known.get(key, ())) == 1:
        return next(iter(known[key]))
    return "".join(k + (str(n) if n > 1 else "") for k, n in key)


def l_edge_formulas(root, known):
    """Resolve missing names from the actual structure indexed by the source line."""
    archive = root / "outputs/high_confidence_pairs" / L_XAS / "raw/L-XAS.json.tgz"
    checksum = digest(archive)
    forms = {}
    with tarfile.open(archive, "r|gz") as reader:
        member = reader.next()
        check(member.isfile() and member.name == "L_XAS.json", "L-edge structure archive changed")
        for i, line in enumerate(reader.extractfile(member), 1):
            item = json.loads(line)
            sites = item["structure"]["sites"]
            formula = from_sites(sites, known)
            forms[i] = (item["mp-id"], item["edge"], int(item["absorbing_atom"]), formula)
    return checksum, forms


@lru_cache(maxsize=150000)
def from_smiles(s):
    from rdkit import rdBase
    from rdkit.Chem import MolFromSmiles, rdMolDescriptors
    # A malformed source SMILES stays unassigned. Keep local logs free of input strings.
    with rdBase.BlockLogs():
        molecule = MolFromSmiles(s)
    return nominal(rdMolDescriptors.CalcMolFormula(molecule)) if molecule is not None else ""


def metric(kind, status, technique):
    check(kind in ("experiment", "simulation") and status in ("curve", "metadata", "review"),
          "unsupported Atlas classification")
    return status if status != "curve" else "eels" if technique.upper() == "EELS" else kind


def aggregate(root):
    """Read every indexed row exactly once. Alternate views never add primary counts."""
    from rdkit import rdBase
    data = defaultdict(lambda: defaultdict(Counter))
    provenance = Counter()
    known = defaultdict(set)
    with db(root, "mp") as con:
        for value, absorber, edge, kind, status, technique in con.execute(
                "select formula,absorber,edge,kind,status,technique from spectra not indexed"):
            formula = nominal(value)
            check(formula and kind == "simulation" and status == "curve" and technique != "EELS",
                  "unexpected MP formula or classification")
            known[reduced_key(composition(formula))].add(formula)
            data[formula][channel(absorber, edge)]["mp"] += 1
            provenance["mp"] += 1
        provenance["mpDuplicates"] = con.execute("select count(*) from archive_aliases").fetchone()[0]
        check(provenance["mp"] + provenance["mpDuplicates"] ==
              con.execute("select sum(lines) from archive_members").fetchone()[0], "MP coverage")
    checksum, source = l_edge_formulas(root, known)
    with db(root, "catalog") as con:
        # Private keys are only needed for connecting variants to their parent.
        parents = {}
        for key, value, absorber, edge, kind, status, tech, dataset, loc, detail in con.execute("""
              select id, formula, absorber, edge, kind, status, technique, dataset, locator,
              case when dataset in (?, ?, ?) then detail else null end from spectra not indexed
              """, (MOLECULES, L_XAS, NB_OXIDE)):
            formula = nominal(value)
            method = "declared"
            if dataset == MOLECULES:
                formula = from_smiles(json.loads(detail)["canon_smiles"])
                method = "molecularFormula"
            if dataset == L_XAS:
                meta = json.loads(detail)
                material, original_edge, site, formula = source.pop(int(meta["source_jsonl_line"]))
                check(material == meta["mp_id"] and original_edge == edge and site == int(meta["site_index"])
                      and checksum == meta["source_archive_sha256"], "L-edge line mismatch")
                method = "siteComposition"
            if dataset == NB_OXIDE:
                formula = nominal(json.loads(detail)["formula_reduced"])
                method = "reducedField"
            # Some steel grades and sample codes are also valid element-token strings.
            # Without a declared dopant model, quarantine mismatched labels.
            if formula and absorber in ELEMENTS and absorber not in composition(formula):
                formula = ""
            if not formula:
                method = "unknown"
            ch = channel(absorber, edge)
            cell = data[formula][ch]
            cell[metric(kind, status, tech)] += 1
            if method not in ("declared", "unknown"):
                cell["derived"] += 1
            parents[key] = cell, hashlib.blake2b(loc.encode(), digest_size=16).digest()
            provenance[method] += 1
        check(not source, "unlinked L-edge lines")
        provenance["catalog"] = len(parents)
        for key, loc in con.execute("select id,locator from variants not indexed"):
            cell, primary = parents[key]
            if hashlib.blake2b(loc.encode(), digest_size=16).digest() == primary:
                provenance["sameLocator"] += 1
            else:
                cell["variants"] += 1
            provenance["variantRows"] += 1
        del parents
        for value, a, e, confidence in con.execute("select formula,absorber,edge,confidence from pairs"):
            check(confidence in ("A_confirmed", "B_probable"), "new pair tier")
            cell = data[nominal(value)][channel(a, e)]
            cell["pairs"] += 1
            cell["confirmed"] += int(confidence == "A_confirmed")
            provenance["pairRows"] += 1
    provenance["rdkit"] = rdBase.rdkitVersion
    return data, dict(provenance)


def compact(value):
    return json.dumps(value, ensure_ascii=True, separators=(",", ":"), allow_nan=False)


def counts(cells):
    raw = [sum(c[i] for c in cells if i < len(c)) for i in range(1, len(COLUMNS))]
    stats = dict(zip(FIELDS, raw))
    stats["computed"] = stats["mp"] + stats["simulation"]
    stats["records"] = stats["computed"] + stats["experiment"]
    stats["indexed"] = stats["records"] + stats["metadata"] + stats["review"] + stats["eels"]
    return stats


def kinds(formula, a, e, c):
    result = {key for key in FIELDS if c[key]}
    if c["mp"]:
        result.add("simulation")
    if not formula:
        result.add("unknown")
    if formula and a and e and c["experiment"] and c["computed"]:
        result.add("both")
    return result


def summary(rows, channels):
    """Facet counts are per distinct formula, never per curve or pair."""
    facets = {k: Counter() for k in ("absorber", "edge", "element", "kind")}
    totals = Counter(formulas=0, groups=0, unknown=0)
    totals.update(counts([]))
    for f, cells in rows:
        stats = counts(cells)
        totals.update(stats)
        totals["groups"] += len(cells)
        if not f:
            totals["unknown"] += stats["indexed"]
            continue
        totals["formulas"] += 1
        labels = set()
        absorbers, edges = set(), set()
        for cell in cells:
            a, e = channels[cell[0]]
            absorbers.add(a)
            edges.add(e)
            labels.update(kinds(f, a, e, counts([cell])))
        facets["absorber"].update(absorbers)
        facets["edge"].update(edges)
        facets["element"].update(composition(f).keys())
        facets["kind"].update(labels)
    return dict(totals=totals, facets={k: dict(sorted(v.items())) for k, v in facets.items()})


def relevance(f, c, q=""):
    return (not f, f != q, f.lower() != q.lower(), not f.lower().startswith(q.lower()),
            -c["confirmed"], -c["pairs"], -c["experiment"], -c["computed"], f)


def pack(data):
    channels = sorted({ch for by_channel in data.values() for ch in by_channel})
    codes = {ch: i for i, ch in enumerate(channels)}
    rows = []
    for f, by_channel in data.items():
        cells = []
        for ch, values in sorted(by_channel.items()):
            check(set(values) <= set(FIELDS), "invalid field")
            cell = [codes[ch], *(values.get(k, 0) for k in FIELDS)]
            while len(cell) > 2 and not cell[-1]:
                cell.pop()
            cells.append(cell)
        rows.append([f, cells])
    rows.sort(key=lambda r: relevance(r[0], counts(r[1])))
    return channels, rows


def wrapper(i):
    return f"globalThis.__ofpAtlasIndex({i},", ");\n"


def export(data, provenance, directory=INDEX):
    directory = Path(directory)
    directory.mkdir(exist_ok=True, parents=True)
    channels, rows = pack(data)
    files, group = [], []
    size = 0

    def write():
        i = len(files)
        prefix, suffix = wrapper(i)
        body = (prefix + "[" + ",".join(group) + "]" + suffix).encode()
        name = f"index-{i}.js"
        check(len(body) < LIMIT, "shard too large")
        (directory / name).write_bytes(body)
        files.append(dict(name=name, bytes=len(body), sha256=hashlib.sha256(body).hexdigest(),
                          rows=len(group)))

    for row in rows:
        packed = compact(row)
        if size + len(packed) >= LIMIT - 80 and group:
            write()
            size, group = 0, []
        size += len(packed) + 1
        group.append(packed)
    if group:
        write()
    index = dict(version=1, columns=COLUMNS, channels=channels, files=files, provenance=provenance,
                 **summary(rows, channels))
    (directory / "manifest.json").write_text(compact(index) + "\n", encoding="utf-8")
    return index


def validate(rows, channels):
    seen = set()
    for f, cells in rows:
        check(type(f) is str and nominal(f) == f and f not in seen and cells, "invalid formula")
        seen.add(f)
        used = set()
        for cell in cells:
            check(2 <= len(cell) <= len(COLUMNS) and all(type(n) is int and n >= 0 for n in cell)
                  and cell[-1] and cell[0] < len(channels) and cell[0] not in used, "invalid cell")
            used.add(cell[0])
            absorber = channels[cell[0]][0]
            check(not f or not absorber or absorber in composition(f), "formula/absorber mismatch")
            c = counts([cell])
            check(c["confirmed"] <= c["pairs"] and c["derived"] <= c["indexed"], "invalid counts")


def read(directory=INDEX):
    directory = Path(directory)
    manifest = json.loads((directory / "manifest.json").read_bytes())
    check(set(manifest) == {"version", "columns", "channels", "files", "provenance", "totals", "facets"},
          "unexpected public fields")
    check(manifest["version"] == 1 and manifest["columns"] == COLUMNS, "unknown catalog version")
    channels = manifest["channels"]
    check(all(list(channel(a, e)) == [a, e] for a, e in channels)
          and len(set(map(tuple, channels))) == len(channels), "invalid channels")
    rows = []
    for i, info in enumerate(manifest["files"]):
        check(set(info) == {"name", "rows", "sha256", "bytes"}, "unexpected shard fields")
        check(info["name"] == f"index-{i}.js", "invalid shard name")
        raw = (directory / info["name"]).read_bytes()
        check(len(raw) == info["bytes"] < LIMIT and hashlib.sha256(raw).hexdigest() == info["sha256"],
              "invalid shard hash")
        prefix, suffix = wrapper(i)
        text = raw.decode("ascii")
        check(text.startswith(prefix) and text.endswith(suffix), "invalid script wrapper")
        batch = json.loads(text[len(prefix):-len(suffix)])
        check(len(batch) == info["rows"], "row count mismatch")
        rows.extend(batch)
    validate(rows, channels)
    check(all(manifest[k] == v for k, v in summary(rows, channels).items()), "inconsistent facets")
    totals, sources = manifest["totals"], manifest["provenance"]
    check(set(sources) <= {"catalog","mp","variantRows","sameLocator","pairRows","rdkit","unknown","declared",
                           "mpDuplicates","molecularFormula","siteComposition","reducedField"}
          and all(type(v) is int and v >= 0 for k, v in sources.items() if k != "rdkit")
          and re.fullmatch(r"[0-9.]{1,20}", sources.get("rdkit","0")), "unexpected provenance")
    check(totals["indexed"] == sources["catalog"] + sources["mp"]
          and totals["mp"] == sources["mp"] and totals["pairs"] == sources["pairRows"]
          and totals["variants"] + sources["sameLocator"] == sources["variantRows"], "inventory mismatch")
    return manifest, rows


def install(dest, directory=INDEX):
    """Validate before publishing. No SQLite, RDKit, Atlas, or network dependency."""
    import shutil
    manifest, _ = read(directory)
    output = Path(dest) / "index"
    output.mkdir(exist_ok=True, parents=True)
    for shard in manifest["files"]:
        shutil.copyfile(Path(directory) / shard["name"], output / shard["name"])
    shutil.copyfile(Path(directory) / "manifest.json", output / "manifest.json")
    return manifest


@lru_cache(maxsize=2)
def _cached(directory, digest_key):
    return read(directory)


def parse(params):
    def text(key, fallback=""):
        value = params.get(key, fallback)
        if isinstance(value, (list, tuple)):
            check(len(value) == 1, "duplicate parameter")
            value = value[0]
        value = str(value).strip().translate(SUBS)
        check(len(value) <= 100, "query too long")
        return value

    kind = text("kind") or "all"
    sort = text("sort") or "relevance"
    check(kind in ["all", *KINDS], "unknown filter")
    check(sort in ("relevance", "formula", "experiment", "simulation", "pairs", "records",
                   "confirmed", "variants", "computed"), "unknown sort")
    offset, limit = text("offset", "0"), text("limit", "25")
    check(re.fullmatch("[0-9]{1,8}", offset) and re.fullmatch("[0-9]{1,3}", limit)
          and 1 <= int(limit) <= 200, "invalid pagination")
    elements = {v.capitalize() for v in re.split(r"[, +，]+", text("element")) if v}
    return dict(q=text("q"), formula=text("formula"), elements=elements,
                a=text("absorber").capitalize(), e=text("edge").upper(),
                kind=kind, sort=sort, offset=int(offset), limit=int(limit))


def _row(f, cells, channels):
    groups = [dict(absorber=channels[c[0]][0], edge=channels[c[0]][1], **counts([c]))
              for c in cells]
    return dict(formula=f, groups=groups, **counts(cells))


def query(params, directory=INDEX):
    """Page nominal groups. 'both' tests the same absorber and edge within one formula.

    The unidentified pool contributes to the coverage totals. A separate
    kind=unknown query returns its channel breakdown, never pseudo-materials.
    """
    directory = Path(directory)
    index, rows = _cached(directory.resolve(), digest(directory / "manifest.json"))
    opts = parse(params)
    channels = index["channels"]
    kind, sort = opts["kind"], opts["sort"]
    a, e, q = opts["a"], opts["e"], opts["q"]
    f_exact = opts["formula"]
    all_rows = not (a or e or q or f_exact or opts["elements"]) and kind == "all"
    if all_rows:
        info = {k: index[k] for k in ("facets", "totals")}
        selected = [(f, cells) for f, cells in rows if f]
    else:
        filtered = []
        for f, cells in rows:
            if f_exact and f != f_exact or q.lower() not in f.lower():
                continue
            if opts["elements"] and not opts["elements"].issubset(composition(f) or {}):
                continue
            keep = []
            for c in cells:
                absorb, edge = channels[c[0]]
                if a and a != (absorb or "?") or e and e != (edge or "?"):
                    continue
                if kind != "all" and kind not in kinds(f, absorb, edge, counts([c])):
                    continue
                keep.append(c)
            if keep:
                filtered.append((f, keep))
        info = summary(filtered, channels)
        selected = [(f, cells) for f, cells in filtered if f or kind == "unknown"]
    if sort == "formula":
        selected.sort(key=lambda row: row[0])
    elif sort != "relevance":
        key = "computed" if sort == "simulation" else sort
        selected.sort(key=lambda row: (-counts(row[1])[key], row[0]))
    elif not all_rows:
        selected.sort(key=lambda row: relevance(row[0], counts(row[1]), q))
    offset, limit = opts["offset"], opts["limit"]
    page = [_row(f, cells, channels) for f, cells in selected[offset:offset + limit]]
    return dict(rows=page, total=len(selected), offset=offset, limit=limit, **info)


def main():
    import argparse
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--data", type=Path, help="regenerate from the root containing xas_atlas")
    cli.add_argument("--directory", type=Path, default=INDEX)
    for name in ("q", "formula", "element", "absorber", "edge", "kind", "sort", "offset", "limit"):
        cli.add_argument("--" + name)
    args = cli.parse_args()
    directory = args.directory.resolve()
    if args.data:
        root = args.data.resolve()
        check(directory != root and not directory.is_relative_to(root / "xas_atlas"), "read-only Atlas")
        export(*aggregate(root), directory)
        print(compact(read(directory)[0]["totals"]))
    else:
        params = {k: v for k, v in vars(args).items() if v is not None and k != "directory"}
        print(compact(query(params, directory)))


if __name__ == "__main__":
    main()
