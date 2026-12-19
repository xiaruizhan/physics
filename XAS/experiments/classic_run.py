"""Serial FEFF10 and optional FDMNES for two published elemental crystal models.

Run in fresh private directories. No PF data is opened by this module.
"""
import argparse
from hashlib import sha256
from itertools import product
import json
import math
import os
from pathlib import Path
import platform
import re
import subprocess
import time

MODULES = "rdinp atomic pot screen opconsat xsph fms mkgtr path genfmt ff2x sfconv".split()
THREADS = {key:"1" for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS",
                                "VECLIB_MAXIMUM_THREADS", "HOST_NUM_FOR_MUMPS")}
FEFF = Path.home()/".local/share/xas-feff-runtime/feff10/bin/Seq"
ELEMENTS = {"Nb": 41, "Zr": 40}
CASES = ("primary","repeat","fine","larger")
LATTICE = {"Nb": (3.3004,3.3004,3.3004,90.,90.,90.),
           "Zr": (3.232,3.232,5.1476,90.,90.,120.)}
BASIS = {"Nb": ((0,0,0),(.5,.5,.5)), "Zr": ((0,0,0),(2/3,1/3,.5))}
ROOT = Path(__file__).resolve().parents[1]


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def cluster(el):
    a,b,c,_,_,gamma = LATTICE[el]
    co = 0. if gamma==90 else -.5
    si = math.sqrt(1-co*co)
    atoms = []
    for shift, site in product(product(range(-5,6),repeat=3), BASIS[el]):
        i,j,k = [s+t for s,t in zip(shift, site)]
        xyz = (a*i+b*co*j,b*si*j,c*k)
        if math.hypot(*xyz) <= 10.:
            atoms.append(xyz)
    return sorted(atoms, key=lambda r:(round(math.hypot(*r),8),*r))


def feff_input(el,case):
    if case not in CASES:
        raise ValueError("unregistered FEFF setting")
    z = ELEMENTS[el]
    coords = cluster(el)
    # Disable the FMS/MKGTR modules explicitly for Zr. Omitting the FMS
    # radius alone can leave MKGTR trying to read an empty gg.bin.
    control = "CONTROL 1 1 1 1 1 1" if el=="Nb" else "CONTROL 1 1 0 1 1 1"
    rows = [f"TITLE Elemental {el} K", "EDGE K", control,
            "COREHOLE FSR", "SCF 4.2 0 50 0.2 3", "ABSOLUTE"]
    if el=="Nb":
        radius = 6.2 if case=="larger" else 5.2
        step = .5 if case=="fine" else 1.
        rows += [f"FMS {radius} 0","RPATH 1.0","XANES 8.0 0.05",
                 "EGRID", f"e_grid -90 150 {step}"]
    else:
        radius = 7.5 if case=="larger" else 6.5
        step = .0375 if case=="fine" else .075
        # XANES without FMS otherwise invokes ExafsGrid84 and overrides xkstep.
        rows += [f"RPATH {radius}",f"XANES 18.5 {step}", "EGRID",
                 "e_grid -15 -1 1",f"k_grid 0 18.5 {step}"]
    rows += ["POTENTIALS", f"0 {z} {el} -1 -1 0.0001 0", f"1 {z} {el} -1 -1 1.0 0","ATOMS"]
    for i,(x,y,w) in enumerate(coords):
        rows.append(f"{x:.10f} {y:.10f} {w:.10f} {int(i!=0)} {el}")
    return "\n".join([*rows,"END",""])


def fdmnes_input(el):
    # FDM only for the near edge. The high-k range requires excessive resolution
    # for the near-edge real-space grid, so request the Green solver there.
    lines = ["Filout","xas", "Range"]
    if el=="Nb":
        lines += ["-90 1 160","Radius","4.0","Adimp","0.20"]
    else:
        lines += ["-10 2 130 10 850 3 1201","Radius","5.0","Green"]
    lines += ["Edge","K","Energpho","Absorber","1","Crystal",
              " ".join(str(x) for x in LATTICE[el])]
    for p in BASIS[el]:
        lines.append(f"{ELEMENTS[el]} " + " ".join(f"{x:.12f}" for x in p))
    return "\n".join([*lines,"Convolution","End",""])


def write(path,value):
    with path.open("x",encoding="utf-8") as f:
        f.write(value)


def program_ok(log, fdm_error=False):
    return not fdm_error and not re.search(r"error:|unreliable|not converged|fatal",log,re.I)


def execute(directory, el, case, seq, fdm=None):
    directory.mkdir(mode=0o700,parents=True,exist_ok=False)
    if fdm is None:
        bins = {name:seq/name for name in MODULES}
        files = {"feff.inp":feff_input(el,case)}
        products = ["xmu.dat"]
    else:
        bins = {"fdmnes":fdm}
        files = {"fdmfile.txt":"1\nrun.inp\n","run.inp":fdmnes_input(el)}
        products = ["xas.txt","xas_conv.txt","xas_bav.txt"]
    for name,text in files.items():
        write(directory/name,text)
    env = dict(os.environ,**THREADS,TMPDIR=str(directory))
    record = dict(case=case,element=el,threads=THREADS,platform=platform.platform(),
                  binaries={k:digest(p) for k,p in bins.items()},seconds={},complete=False)
    log = directory/"console.log"
    with log.open("xb") as console:
        start = time.perf_counter()
        try:
            for name,exe in bins.items():
                tic = time.perf_counter()
                subprocess.run([exe], cwd=directory, env=env, stdout=console,
                               stderr=subprocess.STDOUT, timeout=600, check=True)
                record["seconds"][name] = time.perf_counter()-tic
            record["complete"] = all((directory/f).is_file() for f in products)
        except (subprocess.CalledProcessError,subprocess.TimeoutExpired) as exc:
            record["failure"] = f"{name} {type(exc).__name__}"
        finally:
            record["wall_seconds"] = time.perf_counter()-start
    if not program_ok(log.read_text(errors="replace"), (directory/"fdmnes_error.txt").exists()):
        record.update(complete=False,failure="explicit program error")
    record["sha256"] = {name:digest(directory/name) for name in [*files,*products,log.name]
                        if (directory/name).is_file()}
    write(directory/"record.json",json.dumps(record,indent=2,allow_nan=False)+"\n")
    print(el,case,round(record["wall_seconds"],3),"s",record["complete"],flush=True)
    return record["complete"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",required=True,type=Path,help="new directory outside repository")
    parser.add_argument("--seq",type=Path,default=FEFF)
    parser.add_argument("--fdmnes",type=Path,help="run FDMNES pair only")
    parser.add_argument("--cases",nargs="+",choices=CASES,default=list(CASES))
    args = parser.parse_args()
    out = args.out.resolve()
    if out.is_relative_to(ROOT.parent) or len(set(args.cases))!=len(args.cases):
        parser.error("use a new private directory and distinct configurations")
    seq = args.seq.resolve()
    fdm = args.fdmnes.resolve() if args.fdmnes else None
    out.mkdir(mode=0o700,exist_ok=False)
    succeeded = True
    for case in (["fdmnes"] if fdm else args.cases):
        for el in ELEMENTS:
            succeeded &= execute(out/case/el,el,case,seq,fdm)
    if not succeeded:
        raise SystemExit("incomplete output, inspect private logs")


if __name__=="__main__":
    main()
