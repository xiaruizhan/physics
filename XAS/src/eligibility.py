"""Reject unsupported experimental assignments before looking at fit quality.

An anonymous unknown-composition predictor must not receive the source/catalog
chemistry used here. This is a curatorial gate and a retrieval diagnostic.
"""
from collections import Counter
from fractions import Fraction
from math import gcd, lcm
import re

ELEMENTS = set("""H He Li Be B C N O F Ne Na Mg Al Si P S Cl Ar K Ca Sc Ti V Cr Mn Fe Co Ni Cu Zn
Ga Ge As Se Br Kr Rb Sr Y Zr Nb Mo Tc Ru Rh Pd Ag Cd In Sn Sb Te I Xe Cs Ba La Ce Pr Nd Pm Sm Eu Gd
Tb Dy Ho Er Tm Yb Lu Hf Ta W Re Os Ir Pt Au Hg Tl Pb Bi Po At Rn Fr Ra Ac Th Pa U Np Pu Am Cm Bk Cf
Es Fm Md No Lr Rf Db Sg Bh Hs Mt Ds Rg Cn Nh Fl Mc Lv Ts Og""".split())
TOKEN = re.compile(r"[A-Z][a-z]?|[0-9]+(?:\.[0-9]+)?|[()]")
ELEMENT = re.compile(r"[A-Z][a-z]?")


def _require(ok):
    if not ok:
        raise ValueError("unsupported chemical formula")


def _parse(fragment):
    """Parse one neutral formula unit. No guessing of mixtures or vacancies."""
    tokens = TOKEN.findall(fragment)
    _require(tokens and "".join(tokens)==fragment)
    at = 0

    def factor():
        nonlocal at
        if at < len(tokens) and tokens[at][0].isdigit():
            x = Fraction(tokens[at])
            _require(x > 0)
            at += 1
            return x
        return Fraction(1)

    def body(depth):
        nonlocal at
        _require(depth<20)
        result = Counter()
        while at < len(tokens) and tokens[at] != ")":
            item = tokens[at]
            at += 1
            if item == "(":
                counts = body(depth+1)
                _require(at<len(tokens) and tokens[at]==")")
                at += 1
            else:
                _require(item in ELEMENTS)
                counts = {item:1}
            times = factor()
            for element,n in counts.items():
                result[element] += times*n
        _require(result)
        return result

    leading = factor()
    part = body(0)
    _require(at==len(tokens))
    return {e:leading*n for e,n in part.items()}


def composition(text):
    """Exact reduced ratios for a small documented grammar, else abstain."""
    source = text.strip() if isinstance(text,str) else ""
    source = re.sub(r"^(alpha|beta|gamma|α|β|γ)-","",source)
    source = re.sub(r"\s+foil$","",source)
    source = re.sub(r"(?<=[A-Za-z])\([1-9][0-9]*[+-]\)","",source)
    variable = "," in source
    ratio = None
    elements = sorted(set(ELEMENT.findall(source)) & ELEMENTS)
    try:
        _require(bool(source) and len(source)<=300 and not variable)
        # A period between numbers may indicate a hydrate or a decimal.
        _require(not re.search(r"\d\.\d+H2O$",source))
        source = re.sub(r"(?<!\d)\.(?=\d*H2O$)","·",source)
        values = Counter()
        for fragment in source.split("·"):
            values.update(_parse(fragment))
        common = lcm(*(q.denominator for q in values.values()))
        nums = {k:int(values[k]*common) for k in sorted(values)}
        divisor = gcd(*nums.values())
        ratio = {k:v//divisor for k,v in nums.items()}
    except ValueError:
        pass
    return dict(elements=elements,ratio=ratio,variable_sites=variable)


def compare(source, catalog, absorber):
    """Report evidence conflicts, not the mineral identity or true composition."""
    a,b = composition(source),composition(catalog)
    reasons = []
    missing = sorted(set(a["elements"])-set(b["elements"]))
    extra = sorted(set(b["elements"])-set(a["elements"]))
    if a["variable_sites"] or b["variable_sites"]:
        reasons.append("variable_sites")
    if any(not item["ratio"] and not item["variable_sites"] for item in (a,b)):
        reasons.append("unresolved_formula")
    if absorber not in a["elements"] or absorber not in b["elements"]:
        reasons.append("absorber_absent")
    if missing or extra:
        reasons.append("element_conflict")
        if "H" in missing:
            reasons.append("missing_hydrogen")
    elif a["ratio"] and b["ratio"] and a["ratio"]!=b["ratio"]:
        reasons.append("wrong_ratio")
    return dict(missing_elements=missing,additional_elements=extra,reasons=reasons)


def assess(source, catalog, absorber, candidates, library):
    """A complete multi-candidate list can be screened, never auto-labelled."""
    if len(set(candidates))!=len(candidates):
        raise ValueError("duplicate candidate ID")
    result = compare(source,catalog,absorber)
    reasons = result["reasons"]
    found = [key for key in candidates if key in library and library[key].get("digest")]
    excluded = [key for key in found if compare(
        source,library[key]["formula"],absorber)["reasons"] or compare(
        catalog,library[key]["formula"],absorber)["reasons"]]
    distinct = {library[key]["digest"] for key in found}
    if not candidates:
        reasons.append("no_candidates")
    elif len(found)!=len(candidates):
        reasons.append("missing_spectrum")
    if excluded:
        reasons.append("candidate_mismatch")
    if len(distinct)<len(found):
        reasons.append("duplicate_spectrum")
    if len(distinct)<2:
        reasons.append("insufficient_alternatives")
    return dict(result, available=len(found), distinct=len(distinct),
                missing=[key for key in candidates if key not in found],
                incompatible=excluded,
                decision="abstain" if reasons else "screen_only",
                structure_evidence="not_independently_verified", assignment=None)


def groups(rows):
    """Conservative leakage groups. A common signal need not imply a common UID."""
    parent, by_key = {}, {}

    def root(key):
        while key!=parent[key]:
            parent[key] = parent[parent[key]]
            key = parent[key]
        return key

    for name,uid,signal in rows:
        if not name or name in parent:
            raise ValueError("missing or duplicate record ID")
        parent[name]=name
        for kind,value in (("uid",uid),("signal",signal)):
            if value:
                other = by_key.setdefault((kind,value),name)
                parent[root(name)] = root(other)
    bins = {}
    for key in parent:
        bins.setdefault(root(key),[]).append(key)
    return sorted(sorted(members) for members in bins.values())
