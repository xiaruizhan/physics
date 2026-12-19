"""Additional PF scale and unit checks; never used for model selection."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from time import perf_counter

import numpy as np
from . import classic_check as check, classic_run as stock, pf_inputs, pf_main as pf
from .pf_main import require
from src import atomic_foil, fast_foil, rel_atom, spinor


def allsite_deck(el):
    deck = stock.fdmnes_input(el).splitlines()
    # A short extra all-site output around the 19 keV region. No convolution
    # or fitting here. Compare just the two equivalent sites with their sum.
    deck[deck.index("Range")+1] = ("10 2 30" if el=="Nb" else "994 3 1024")
    deck[deck.index("Convolution")] = "Allsite"
    return "\n".join([*deck,""])


def normalization_deck(el):
    return stock.feff_input(el,"primary").replace("\nABSOLUTE\n","\n")


def normalize_runs(out, seq):
    for el in stock.ELEMENTS:
        f = out/"normal"/el
        f.mkdir(parents=True)
        stock.write(f/"feff.inp",normalization_deck(el))
        with (f/"console.log").open("xb") as logfile:
            for name in stock.MODULES:
                subprocess.run([(seq/name).resolve()],cwd=f,stdout=logfile,stderr=subprocess.STDOUT,
                               env=dict(os.environ,**stock.THREADS,TMPDIR=str(f)),timeout=600,check=True)
        stock.write(f/"feff.json",json.dumps({k:stock.digest(seq/k) for k in stock.MODULES}))


def audit_runs(out, fdm, seq):
    out = out.resolve()
    require(not out.is_relative_to(stock.ROOT.parent), "new private directory only")
    out.mkdir(mode=0o700,exist_ok=False)
    for el in stock.ELEMENTS:
        f = out/el
        f.mkdir()
        stock.write(f/"fdmfile.txt","1\nrun.inp\n")
        stock.write(f/"run.inp",allsite_deck(el))
        with (f/"console.log").open("xb") as logfile:
            subprocess.run([fdm.resolve()],cwd=f,stdout=logfile,stderr=subprocess.STDOUT,
                           env=dict(os.environ,**stock.THREADS,TMPDIR=str(f)),timeout=600,check=True)
        stock.write(f/"fdm.sha256",stock.digest(fdm))
        print("Allsite",el,flush=True,file=sys.stderr)
    for el in stock.ELEMENTS:
        f = out/"feff"/el
        f.mkdir(parents=True)
        stock.write(f/"feff.inp",stock.feff_input(el,"primary"))
        for name in stock.MODULES:
            with (f/(name+".log")).open("xb") as logfile:
                subprocess.run([(seq/name).resolve()],cwd=f,stdout=logfile,stderr=subprocess.STDOUT,
                               env=dict(os.environ,**stock.THREADS,TMPDIR=str(f)),timeout=600,check=True)
        stock.write(f/"feff.json",json.dumps({k:stock.digest(seq/k) for k in stock.MODULES}))
        print("FEFF",el,flush=True,file=sys.stderr)
    normalize_runs(out,seq)


def allsite_sum(cell, first, second):
    require(cell.shape == first.shape == second.shape == (11,2)
            and np.array_equal(cell[:,0],first[:,0]) and np.array_equal(cell[:,0],second[:,0])
            and np.isfinite([cell,first,second]).all() and np.min([cell,first,second])>0.,
            "missing or different all-site supports")
    mismatch = float(np.max(abs(first[:,1]/second[:,1]-1)))
    closure = float(np.max(abs(cell[:,1]/(first[:,1]+second[:,1])-1)))
    require(mismatch<1.e-6 and closure<1.e-6, "not a sum of two equivalent absorbers")
    return {"points":len(cell),"site_mismatch":mismatch,"sum_relative_error":closure}


def check_normalization(absolute, normalized, scale):
    require(normalized.shape == absolute.shape and np.array_equal(absolute[:,:3], normalized[:,:3])
            and (absolute[:,3:5] > 0).all() and 0.<scale<1., "different grids or bad edge scale")
    err = float(np.max(abs(normalized[:,3:5] * scale / absolute[:,3:5] - 1.)))
    # The scale printed in the normalized file has five significant digits.
    require(err<5.1e-5, "normalized xmu and ABSOLUTE disagree")
    return err


def unit_evidence(work, folder, el, doc):
    f = folder/el
    require((f/"fdm.sha256").read_text()==doc["electronic_runs"]["fdmnes"][el]["binaries"]["fdmnes"]
            and (f/"run.inp").read_text()==allsite_deck(el), "wrong all-site program or deck")
    names = ("xas.txt","xas_atom1.txt","xas_atom2.txt")
    raw, first, second = [np.loadtxt(f/k,skiprows=2) for k in names]
    info = allsite_sum(raw,first,second)
    parent = np.loadtxt(work/"fdm"/"fdmnes"/el/"xas.txt",skiprows=2)
    i = np.searchsorted(parent[:,0],raw[:,0])
    require(np.array_equal(raw,parent[i]), "not the same raw FDMNES sites")
    info["sha256"] = {k:stock.digest(f/k) for k in ["run.inp",*names]}
    g = folder/"feff"/el
    require(json.loads((g/"feff.json").read_text()) == doc["electronic_runs"]["primary"][el]["binaries"]
            and (g/"feff.inp").read_text()==stock.feff_input(el,"primary")
            and np.array_equal(np.loadtxt(g/"xmu.dat"),
                               np.loadtxt(work/"native"/"primary"/el/"xmu.dat")),
            "inconsistent module audit")
    flags = {}
    for name in stock.MODULES:
        log = (g/(name+".log")).read_text()
        require(not re.search(r"error:|fatal|unreliable|not converged", log, re.I),
                "simulation reported error")
        flag = sorted(set(re.findall(r"IEEE_\w+_FLAG",log)))
        if flag:
            flags[name] = flag
    normal = folder/"normal"/el
    txt = (normal/"xmu.dat").read_text()
    scale = float(re.search(r"xsedge\+ *50, used to normalize mu\s+(\S+)",txt)[1])
    require((normal/"feff.inp").read_text()==normalization_deck(el)
            and (normal/"feff.json").read_text()==(g/"feff.json").read_text()
            and "Error:" not in (normal/"console.log").read_text(), "invalid normalization run")
    err = check_normalization(np.loadtxt(g/"xmu.dat"),np.loadtxt(normal/"xmu.dat"),scale)
    return dict(fdmnes_allsite=info, feff_module_flags=flags,
                normalized_scale_A2=scale, normalization_max_relative_error=err,
                normalized_sha256=stock.digest(normal/"xmu.dat"),
                feff_repeat_exact=True, feff_xmu_sha256=stock.digest(g/"xmu.dat"))


def non_k_reference(lib, x, el):
    """Use the original C++ implementation with its published tolerances."""
    start = perf_counter()
    a = rel_atom.solve(stock.ELEMENTS[el],intervals=2400,tol=1.e-10)
    require(a.converged,"RLDA convergence failure")
    def sigma(energy):
        channels = spinor.outer_shells(lib,a,energy)
        require(len(channels)==14 and "1s1/2" not in channels, "wrong shell set")
        return sum(channels.values())
    result, err = atomic_foil._interpolate(sigma,pf.RANGE,x)
    seconds = perf_counter()-start
    exact = sigma(x)
    return result, exact, dict(native_reconstruction_s=seconds,
                               interpolation_relative_error_11=err,
                               interpolation_relative_error_428=float(np.max(abs(result/exact-1.))))


def table_anchor(path, el, x):
    non_k,_ = check.kissel(path, np.r_[x,20000.], el)
    blocks = dict(block.split("\n",1) for block in path.read_text().split("*BLOCK:")[1:])
    def at(name):
        data = np.array([line.split()[:2] for line in blocks[name].split("*** END OF DATA ***")[0]
                         .splitlines() if re.match(r"^\s*\d\.\d+E[+-]\d+\s+\d\.\d+E",line)],float)
        if name == "TOTAL":
            exact = data[data[:,0]==20.,1]
            require(len(exact)==1 and exact[0]>0., "missing total 20 keV knot")
            return 1.e-6*exact
        a = data[(data[:,0]>=17.) & (data[:,0]<=21.)]
        e = np.r_[x,20000.]/1000.
        require((a[:,1]>0.).all() and (np.diff(a[:,0])>0).all()
                and a[-1,0]>=e.max(), "unusable Kissel anchor")
        out = np.zeros_like(e)
        valid = e >= a[0,0]
        # The only sub-threshold anchor is 18.94 keV for the Nb K channel.
        require(valid.all() or (name=="K" and el=="Nb" and np.all(e[~valid] <= 18.94)),
                "outside table support")
        out[valid] = 1.e-6*np.exp(np.interp(np.log(e[valid]),np.log(a[:,0]),np.log(a[:,1])))
        return out
    k = 2.*at("K")
    # This total is queried only at the exact 20 keV knot, away from the edge.
    total = at("TOTAL")[-1]
    nist_total = {"Nb":77.12,"Zr":72.37}[el]
    photo = float(total*6.02214076e5/pf.FOILS[el]["g_mol"])
    return k[:-1],non_k[:-1],dict(kissel_total_photo_cm2_g=photo,
                                    nist_total_attenuation_cm2_g=nist_total,
                                    kissel_photo_over_nist_total=photo/nist_total)


def run(root, work, folder):
    require(not folder.resolve().is_relative_to(stock.ROOT.parent), "private audit directory required")
    doc = json.loads((work/"report.json").read_text())
    check.verify(doc)
    local = json.loads((work/"points.json").read_text())
    d = pf_inputs.load_inputs(root)
    rows = pf.grid(d)
    x = d.nb_energy[rows]
    require(np.array_equal(x, local["energy_eV"]) and rows.tolist()==local["row_index"]
            and pf_inputs.manifest(d)==doc["source"], "different PF inputs")
    channels, records = check.stock_curves(work,x)
    require(records==doc["electronic_runs"], "different stock artifacts")
    result = {"scope":"post_reveal_units_only","ranked":False, "foils":{}}
    require(all(np.array_equal(v,local["K_Mb"][key][el])
                for key,pair in channels.items() for el,v in pair.items()),
            "different K channels in the local file")
    checks, direct = {}, {}
    src = stock.ROOT/"native/spinor.cpp"
    with tempfile.TemporaryDirectory(dir=folder) as tmp:
        exe = Path(tmp)/"spinor.so"
        subprocess.run([os.environ.get("CXX","c++"), *fast_foil.FLAGS, str(src),"-o",str(exe)],
                       env=dict(os.environ,TMPDIR=tmp,CLANG_MODULE_CACHE_PATH=tmp),check=True)
        lib = fast_foil.load_library(exe, fast=False).xas_spinor_v1
        result.update(cpp_sha256=stock.digest(src), cpp_flags=fast_foil.FLAGS)
        for el,z in stock.ELEMENTS.items():
            item = unit_evidence(work,folder,el,doc)
            checks[el],direct[el],rlda = non_k_reference(lib,x,el)
            independent = np.asarray(local["non_K_Mb"]["rlda"][el])
            diff = float(np.max(abs(checks[el]/independent-1.)))
            require(diff < 1.e-6 and rlda["interpolation_relative_error_428"] < 1.e-4,
                    "non-K implementation check failed")
            rlda["vs_independent_numpy_max_relative_error"] = diff
            q = np.array([18940.,19000.,19080.])
            k,other,scale = table_anchor(work/f"{z:03d}_pe0sl", el, q)
            expected_non_k,_ = check.kissel(work/f"{z:03d}_pe0sl",x,el)
            require(np.array_equal(expected_non_k,local["non_K_Mb"]["kissel"][el]),
                    "different Kissel background in the local file")
            signals = {"feff_K":channels["primary"][el], "feff_mu0":channels["atomic_K"][el],
                       "fdmnes_K":channels["fdmnes"][el], "RLDA_non_K":direct[el],
                       "Kissel_non_K":np.array(local["non_K_Mb"]["kissel"][el])}
            # Query the native grids at each diagnostic energy, not a resampled plot.
            native = np.loadtxt(work/"native"/"primary"/el/"xmu.dat")
            conv = np.loadtxt(work/"fdm"/"fdmnes"/el/"xas_conv.txt",skiprows=1)
            require(abs(q.min()-x.min())<10. and x.max()>=q.max(), "bad anchors")
            anchors = dict(energy_eV=q.tolist(),Kissel_K=k.tolist(),Kissel_non_K=other.tolist(),
                           feff_K=(np.interp(q,native[:,0],native[:,3])*100.).tolist(),
                           feff_mu0=(np.interp(q,native[:,0],native[:,4])*100.).tolist(),
                           fdmnes_K=(np.interp(q,conv[:,0],conv[:,1])/2.).tolist(),
                           RLDA_non_K=np.interp(q,x,direct[el]).tolist())
            stats = {name:np.quantile(y,[0,.5,1]).tolist() for name,y in signals.items()}
            item.update(rlda=rlda, comparison_20keV=scale, anchor_Mb_per_atom=anchors,
                        min_median_max_428_Mb_per_atom=stats)
            result["foils"][el] = item
    result["max_relative_change_I1_direct_cpp"] = {}
    for name in ("feff","fdmnes"):
        channel = check.MODELS[name][0]
        tau = {el:pf.depth(el,channels[channel][el]+direct[el]) for el in stock.ELEMENTS}
        pred,_ = pf.transfer(d,rows,tau)
        err = float(np.max(abs(pred/np.array(local["predicted_I1"][name])-1.)))
        require(err < 1.e-6, "direct background changed the transfer")
        result["max_relative_change_I1_direct_cpp"][name] = err
    verify(result)
    return result


def verify(report):
    require(report["scope"]=="post_reveal_units_only" and report["ranked"] is False
            and set(report["foils"])==set(stock.ELEMENTS), "wrong unit audit scope")
    for el, rec in report["foils"].items():
        info = rec["fdmnes_allsite"]
        require(info["points"]==11 and 0<=info["site_mismatch"]<1.e-6
                and 0<=info["sum_relative_error"]<1.e-6 and rec["feff_repeat_exact"]
                and 0<=rec["normalization_max_relative_error"]<5.1e-5
                and 0 < rec["normalized_scale_A2"] < 1., "site or FEFF units inconsistent")
        require(rec["rlda"]["vs_independent_numpy_max_relative_error"]<1.e-6
                and rec["rlda"]["interpolation_relative_error_428"]<1.e-4,
                "different background projects onto PF")
        require(rec["anchor_Mb_per_atom"]["energy_eV"] == [18940.,19000.,19080.]
                and rec["comparison_20keV"]["nist_total_attenuation_cm2_g"] ==
                    {"Nb":77.12,"Zr":72.37}[el], "wrong diagnostic anchors")
    checks = report["max_relative_change_I1_direct_cpp"]
    require(set(checks)=={"feff","fdmnes"} and all(0<=v<1.e-6 for v in checks.values()),
            "direct background changes predictions")
    return True


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--atlas-root", required=True, type=Path)
    cli.add_argument("--work", required=True, type=Path)
    cli.add_argument("--audit-dir", required=True, type=Path)
    cli.add_argument("--fdmnes", type=Path, help="with this option run extra simulations first")
    cli.add_argument("--seq", type=Path, default=stock.FEFF)
    args = cli.parse_args()
    if args.fdmnes:
        audit_runs(args.audit_dir,args.fdmnes,args.seq)
    print(json.dumps(run(args.atlas_root,args.work,args.audit_dir),indent=2,allow_nan=False))


if __name__=="__main__":
    main()
