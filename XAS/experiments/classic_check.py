"""Reconstruct PF-Main/1 scores from private FEFF10/FDMNES artifacts.

Explicitly post-reveal. No peak alignment, parameter estimation or downloading.
"""
import argparse
import json
from pathlib import Path
from hashlib import sha256
import re
from time import perf_counter

import numpy as np

from . import classic_run as stock, pf_crosscheck as audit, pf_inputs, pf_main as pf
from .pf_main import require
from src import atomic_foil, rel_atom

PF_REPORT = stock.ROOT / "results/pf-reveal.json"
KISSEL = {"Nb": "9db427cbe6e8ed30007942d878b2fb04165611f667c92d24ad83fef3616fa748",
          "Zr": "4f01ac905285cf386562b05b5a0f9d07d914afe74f5768a99c2b6b3687a0dfa9"}
FDM_EDGE = {"Nb": 18986., "Zr": 17998.}
MODELS = {
    "feff": ("primary", "rlda"),
    "feff_mu0": ("atomic_K", "rlda"),
    "feff_K_only": ("primary", None),
    "feff_fine": ("fine", "rlda"),
    "feff_larger": ("larger", "rlda"),
    "fdmnes": ("fdmnes", "rlda"),
    "feff_kissel": ("primary", "kissel"),
    "fdmnes_kissel": ("fdmnes", "kissel"),
}


def table_check(a, ncol, x):
    require(a.ndim == 2 and a.shape[1] == ncol and len(a) >= 2
            and np.isfinite(a).all() and (np.diff(a[:, 0]) > 0).all(),
            "non-finite, duplicate or unordered native grid")
    lo, hi = float(x.min()), float(x.max())
    e = a[:, 0]
    require(e[0] <= lo < hi <= e[-1], "energy outside native grid")
    return slice(e.searchsorted(lo, side="right") - 1, e.searchsorted(hi) + 1)


def manifest(directory, el, case):
    rec = json.loads((directory/"record.json").read_text())
    fdm = case == "fdmnes"
    expected = ({"fdmfile.txt": "1\nrun.inp\n", "run.inp": stock.fdmnes_input(el)}
                if fdm else {"feff.inp": stock.feff_input(el, case)})
    files = set(expected) | {"console.log"} | (
        {"xas.txt", "xas_conv.txt", "xas_bav.txt"} if fdm else {"xmu.dat"})
    require(rec["case"] == case and rec["element"] == el and rec["complete"] is True
            and rec["threads"] == stock.THREADS and rec["wall_seconds"] > 0
            and set(rec["binaries"]) == set(rec["seconds"]) == (
                {"fdmnes"} if fdm else set(stock.MODULES)), "incomplete or mixed run")
    require(all((directory/k).read_text() == v for k,v in expected.items())
            and rec["sha256"] == {k:stock.digest(directory/k) for k in files},
            "stock input, log or output differs")
    log = (directory/"console.log").read_text()
    require(stock.program_ok(log, (directory/"fdmnes_error.txt").exists()),
            "stock simulation reported error")
    rec["ieee_flags"] = sorted(set(re.findall(r"IEEE_\w+_FLAG", log)))
    return rec, log


def feff(a, head, log, x, el, case):
    """Two selected K cross sections, in Mb per atom, on the exact PF grid."""
    band = table_check(a, 6, x)
    edge = re.search(r"xsedge\+ *50, used to normalize mu\s+(\S+)", head)
    shift = re.search(r"Energy zero shift, vr, vi\s+(\S+)\s+(\S+)", head)
    scf = re.search(r"Convergence reached in\s+(\d+) iterations", log)
    paths = re.search(r"(\d+)/\s*(\d+) paths used", head)
    z = stock.ELEMENTS[el]
    require("Fixing edge energy from Elam table" not in log and "FEFF 10.0.0" in head and re.search(rf"Abs\s+Z={z} .+ K\s+shell", head)
            and edge and float(edge[1]) == 1. and shift and float(shift[1]) == float(shift[2]) == 0.
            and re.search(r"omega\s+e\s+k\s+mu\s+mu0\s+chi", head),
            "unexpected FEFF columns, energy shift or non-absolute scale")
    require(scf and int(scf[1]) <= 50 and paths and "Done with module: XAS spectra" in log
            and (int(paths[1]) > 0) == (el == "Zr"), "SCF, path or output incomplete")
    require((a[band,3:5] >= 0).all() and np.max(abs(a[:,3] - a[:,4] - a[:,5])) < 2.e-14,
            "negative K on required support or mu != mu0 + chi")
    zero = np.flatnonzero(abs(a[:,2]) < 1.e-7)
    step = np.diff(a[band, 0 if el == "Nb" else 2])
    cap = (1. if el == "Nb" else .075) * (.5 if case == "fine" else 1.)
    require(len(zero) == 1 and len(step) and (step > 0).all() and step.max() <= cap + 1.e-5,
            "unresolved energy grid or missing k=0")
    info = dict(k_zero_eV=float(a[zero[0],0]), iterations=int(scf[1]),
                paths_used=int(paths[1]), paths_total=int(paths[2]),
                energy_coverage_eV=[float(a[0,0]), float(a[-1,0])],
                max_step_in_window=float(step.max()), step_unit="eV" if el=="Nb" else "1/A",
                grid_size=len(a), support_points=len(step)+1)
    return [100.*np.interp(x,a[:,0],a[:,j]) for j in (3,4)], info


def fdmnes(directory, x, el, log):
    src = directory / "xas.txt"
    with src.open() as stream:
        row, names = stream.readline().split("=",1)
        require("natomsym_f" in names and stream.readline().split() == ["Energy","<xanes>"],
                "ambiguous FDMNES columns")
    fields = list(map(float,row.split()))
    a,b,c = stock.LATTICE[el][:3]
    volume = a*b*c*(1. if el == "Nb" else np.sqrt(.75))
    require(len(fields) == 15 and fields[:4] == [FDM_EDGE[el],stock.ELEMENTS[el],1.,1.]
            and abs(fields[10]-volume) < 1.e-4 and fields[13] == len(stock.BASIS[el]) == 2
            and "Revision 21st of January 2021" in log, "wrong cell, version or edge")
    match = re.search(r"Gamma_hole\s*=\s*([^,]+), E_cut\s*=\s*([^,]+), Shift\s*=\s*(\S+) eV",log)
    require(match and float(match[3]) == 0., "missing or nonzero shift")
    conv = directory/"xas_conv.txt"
    require(conv.read_text().splitlines()[0].split()==["Energy","<xanes>"], "wrong convolution")
    raw = np.loadtxt(src,skiprows=2)
    data = np.loadtxt(conv,skiprows=1)
    band = table_check(data,2,x)
    table_check(raw,2,x)
    require(np.array_equal(data[:,0],raw[:,0]) and (data[band,1] > 0).all()
            and np.diff(data[band,0]).max() <= (1 if el=="Nb" else 3), "invalid FDMNES output")
    info = dict(table_edge_eV=fields[0], multiplier=fields[13], unit_cell_A3=fields[10],
                gamma_hole_eV=float(match[1]), cut_eV=float(match[2]), grid_size=len(data),
                energy_coverage_eV=[float(data[0,0]),float(data[-1,0])])
    return np.interp(x,data[:,0],data[:,1])/fields[13], info


def kissel(path, x, el):
    """Only the 14 occupied non-K channels. Never interpolate TOTAL across K."""
    require(stock.digest(path)==KISSEL[el], "unexpected Kissel file")
    parts = dict(block.split("\n",1) for block in path.read_text().split("*BLOCK:")[1:])
    occ = [float(row.split()[4]) for row in parts["CONFIGURATION"].splitlines()
           if re.match(r"^\s*\d+\s+-?\d+\s+\d+\s+",row) and len(row.split()) == 8]
    shells = list(parts)[3:]
    require(len(occ) == len(shells) == 15 and shells[0] == "K" and occ[0] == 2
            and abs(sum(occ)-stock.ELEMENTS[el]) < 1.e-5, "wrong occupation")
    def xs(name):
        lines = parts[name].split("*** END OF DATA ***")[0].splitlines()
        # Reject metadata and use only the two numeric columns (possibly with '*').
        values = [line.split() for line in lines if re.match(r"^\s*\d\.\d+E[+-]\d+\s+\d\.\d+E",line)]
        data = np.array([v[:2] for v in values],float)
        # The 20 keV comparison is always a literal knot, never an extrapolation.
        at20 = data[data[:,0]==20.,1]
        require(len(at20)==1 and at20[0]>0, "missing closure point")
        return data, float(at20[0]), any(len(v)>2 and 18.<float(v[0])<21. for v in values)
    sigma = np.zeros_like(x)
    total = xs("TOTAL")[1]
    closure, extended = 0., []
    for name,n in zip(shells,occ):
        a,v,flag = xs(name)
        closure += n*v
        if name == "K":
            continue
        if flag:
            extended.append(name)
        require("barns/electron" in parts[name], "wrong subshell units")
        # Restrict interpolation to the smooth range that contains all PF energies.
        band = a[(a[:,0]>=15.) & (a[:,0]<=25.)]
        table_check(band,2,x/1000.)
        require((band[:,1]>0).all(), "invalid non-K tabulation")
        sigma += n*np.exp(np.interp(np.log(x/1000.),np.log(band[:,0]),np.log(band[:,1])))
    require(abs(closure/total-1) < 1.e-4, "occupied subshells disagree with TOTAL")
    return sigma*1.e-6, dict(sha256=KISSEL[el],closure_20keV=closure/total-1,
                             extended_near_19keV=extended, non_K_count=len(occ)-1)


def rlda(x, el):
    """Neutral RLDA non-K only using the PF independent NumPy implementation."""
    z = stock.ELEMENTS[el]
    atom = rel_atom.solve(z, intervals=2400, tol=1.e-10)
    non_k = [k for k in atom.occupations if k != "1s1/2"]
    require(atom.converged and atom.occupations["1s1/2"]==2 and len(non_k)==14
            and abs(sum(atom.occupations.values())-z)<1.e-8, "wrong RLDA occupations")
    def background(photons):
        channels = []
        for name in non_k:
            onset = -audit.HARTREE_EV * atom.eigenvalues[name]
            require(0 < onset < pf.RANGE[0], "non-K threshold in range")
            channels.append(audit._shell(atom,name,photons,onset))
        require(np.isfinite(channels).all() and np.min(channels) >= 0, "invalid non-K channel")
        return sum(channels)
    out, err = atomic_foil._interpolate(background,pf.RANGE,x)
    return out, dict(non_K_count=len(non_k), max_interp_relative_error=err)


def stock_curves(work, x):
    channels = {k:{} for k in (*stock.CASES, "atomic_K", "fdmnes")}
    reports = {}
    primary = {}
    for case in (*stock.CASES,"fdmnes"):
        reports[case] = {}
        for el in stock.ELEMENTS:
            directory = work / ("fdm" if case=="fdmnes" else "native") / case / el
            rec, log = manifest(directory, el, case)
            if case=="fdmnes":
                channels[case][el], info = fdmnes(directory, x, el, log)
            else:
                path = directory/"xmu.dat"
                data = np.loadtxt(path)
                values, info = feff(data, path.read_text(), log, x, el, case)
                channels[case][el] = values[0]
                if case == "primary":
                    primary[el] = data
                    channels["atomic_K"][el] = values[1]
                if case == "repeat":
                    require(np.array_equal(primary[el],data), "not numerically repeatable")
                    info["all_columns_repeat_exact"] = True
            rec.update(info)
            reports[case][el] = rec
    return channels, reports


def scores(x, pred, observed, prior, nb_zero):
    err = pred/observed - 1.
    masks = {"below": x < prior, "gap": (x >= prior)&(x < pf.EDGE), "above": x >= pf.EDGE}
    diag = (x >= min(pf.EDGE, nb_zero)) & (x < max(pf.EDGE, nb_zero))
    return dict(near_edge=pf.metrics(err), **{k:pf.metrics(err[v]) for k,v in masks.items()},
                log_step=pf.contrast(x,np.log1p(err)),
                between_PF_and_FEFF_zero=pf.metrics(err[diag]) if diag.any() else None,
                outside_PF_and_FEFF_zero=pf.metrics(err[~diag]) if (~diag).any() else None,
                between_mare_contribution=float(np.abs(err[diag]).sum()/len(x)))


def run(root, work, points=None):
    work = Path(work).resolve()
    if points:
        points = Path(points).resolve()
        require(points.parent == work and not points.exists() and not points.is_symlink()
                and not work.is_relative_to(stock.ROOT.parent), "new private file only")
    frozen = json.loads(PF_REPORT.read_text())
    d = pf_inputs.load_inputs(root)
    rows = pf.grid(d)
    x = d.nb_energy[rows]
    manifest_pf = pf_inputs.manifest(d)
    require(frozen["packet_sha256"] == audit.PACKET and frozen["version"] == pf.VERSION
            and frozen["rows"] == len(x) == 428 and frozen["foils"] == pf.FOILS
            and frozen["window_eV_left_closed"] == list(pf.RANGE)
            and all(frozen[k]==v for k,v in manifest_pf.items()), "PF manifest mismatch")
    channels, runs = stock_curves(work, x)
    background = {"rlda":{}, "kissel":{}}
    evidence = {"rlda":{}, "kissel":{}}
    for el,z in stock.ELEMENTS.items():
        start = perf_counter()
        background["rlda"][el], info = rlda(x,el)
        evidence["rlda"][el] = dict(info, reconstruction_seconds=perf_counter()-start)
        start = perf_counter()
        background["kissel"][el], info = kissel(work/f"{z:03d}_pe0sl",x,el)
        evidence["kissel"][el] = dict(info, reconstruction_seconds=perf_counter()-start)
    predictions, models = {}, {}
    for name,(k,non_k) in MODELS.items():
        parts = {el:(pf.depth(el,channels[k][el]), pf.depth(el,background[non_k][el])
                     if non_k else np.zeros_like(x)) for el in stock.ELEMENTS}
        tau = {el:a+b for el,(a,b) in parts.items()}
        predictions[name], control = pf.transfer(d,rows,tau)
        models[name] = dict(K=k, non_K=non_k,
                            energy_source="FDMNES_table" if k=="fdmnes" else "FEFF_native_omega",
                            optical_depth={el:dict(K_mean=float(a.mean()),non_K_mean=float(b.mean()),
                                                   total_contrast=pf.contrast(x,a+b))
                                           for el,(a,b) in parts.items()})
    # No target reads before all electronic predictions and transfers are complete.
    observed = pf_inputs.open_target(root)[rows]
    baseline = pf.metrics(control/observed-1)
    require(abs(baseline["mare"]-frozen["control"]["mare"])<1.e-12, "different PF transfer")
    prior = frozen["physics"]["Nb"]["delta_scf_eV"]
    zero = runs["primary"]["Nb"]["k_zero_eV"]
    for name,pred in predictions.items():
        metrics = scores(x,pred,observed,prior,zero)
        models[name].update(metrics)
        models[name]["max_abs_prediction_change_vs_feff"] = float(
            np.abs(pred/predictions["feff"]-1).max())
    if points:
        def arrays(obj):
            return {k:v.tolist() for k,v in obj.items()}
        local = dict(row_index=rows.tolist(),energy_eV=x.tolist(), observed_I1=observed.tolist(),
                     I0=d.nb_i0[rows].tolist(), no_contrast_I1=control.tolist(),
                     predicted_I1=arrays(predictions), K_Mb={k:arrays(v) for k,v in channels.items()},
                     non_K_Mb={k:arrays(v) for k,v in background.items()})
        stock.write(points, json.dumps(local,allow_nan=False)+"\n")
    report = dict(version="Classic-PF/1", scope="post_reveal_development", source=manifest_pf,
                  transfer=pf.VERSION, archived_packet_sha256=audit.PACKET,
                  rows=len(x), target=3639, transfer_sample=3640, foils=pf.FOILS,
                  window_eV_left_closed=list(pf.RANGE), fixed_breaks_eV=[prior,pf.EDGE],
                  fit_to_experiment=False, independent_blind_test=False, admission=None,
                  eligible_for_material_ranking=False, eligible_for_timing_ranking=False,
                  control=baseline, prior_rlda=frozen["scores"]["near_edge"],
                  electronic_runs=runs, backgrounds=evidence, models=models,
                  settings_sha256=stock.digest(stock.ROOT/"theory/classic_plan.md"))
    verify(report)
    return report


def verify(doc):
    """Portable consistency checks only. Scientific rerun requires both originals."""
    require(doc["version"]=="Classic-PF/1" and doc["scope"]=="post_reveal_development"
            and doc["admission"] is None and not any(doc[k] for k in (
                "eligible_for_material_ranking","eligible_for_timing_ranking",
                "fit_to_experiment","independent_blind_test")), "scope inflated")
    require(doc["rows"]==428 and doc["foils"]==pf.FOILS
            and (doc["target"],doc["transfer_sample"])==(3639,3640)
            and doc["archived_packet_sha256"]==audit.PACKET
            and doc["window_eV_left_closed"]==list(pf.RANGE)
            and doc["settings_sha256"]==stock.digest(stock.ROOT/"theory/classic_plan.md"),
            "wrong PF task or settings")
    archive = json.loads(PF_REPORT.read_text())
    require(doc["transfer"]==pf.VERSION and doc["fixed_breaks_eV"]==
            [archive["physics"]["Nb"]["delta_scf_eV"],pf.EDGE]
            and {"predictor_sha256", "source_records", "angle_source", "verified_response"}
            <= doc["source"].keys() and all(archive[k]==v for k,v in doc["source"].items())
            and doc["prior_rlda"]==archive["scores"]["near_edge"]
            and abs(doc["control"]["mare"]-archive["control"]["mare"])<1.e-12,
            "PF inputs or no-contrast baseline changed")
    runs = doc["electronic_runs"]
    require(set(runs)==set(stock.CASES)|{"fdmnes"}, "incomplete trial")
    for case,pair in runs.items():
        require(set(pair)==set(stock.ELEMENTS), "missing foil")
        for el,rec in pair.items():
            lo,hi = rec["energy_coverage_eV"]
            require(rec["case"]==case and rec["element"]==el and rec["complete"]
                    and lo<=pf.RANGE[0] and hi>=pf.RANGE[1] and rec["threads"]==stock.THREADS
                    and 0 < sum(rec["seconds"].values()) <= rec["wall_seconds"]
                    and rec["binaries"]==pair["Nb"]["binaries"], "invalid stock record")
            is_fdm = case=="fdmnes"
            deck = stock.fdmnes_input(el) if is_fdm else stock.feff_input(el,case)
            file = "run.inp" if is_fdm else "feff.inp"
            require(rec["sha256"][file]==sha256(deck.encode()).hexdigest()
                    and all(re.fullmatch(r"[0-9a-f]{64}",x) for x in rec["sha256"].values())
                    and set(rec["seconds"])==set(rec["binaries"])==
                        ({"fdmnes"} if is_fdm else set(stock.MODULES)), "invalid evidence manifest")
            if is_fdm:
                require(rec["table_edge_eV"]==FDM_EDGE[el] and rec["multiplier"]==2.,
                        "wrong table or absorbers")
            else:
                require(rec["binaries"]==runs["primary"]["Nb"]["binaries"]
                        and (case!="repeat" or rec["all_columns_repeat_exact"])
                        and rec["max_step_in_window"] <= (1 if el=="Nb" else .075)
                        * (.5 if case=="fine" else 1.) + 1.e-5, "bad resolution or repeat")
            back = doc["backgrounds"]
            require(back["rlda"][el]["non_K_count"] == back["kissel"][el]["non_K_count"] == 14
                    and 0 <= back["rlda"][el]["max_interp_relative_error"]<1.e-4
                    and abs(back["kissel"][el]["closure_20keV"])<1.e-4
                    and back["kissel"][el]["sha256"]==KISSEL[el], "bad non-K background")
    require(set(doc["models"])==set(MODELS), "missing comparison")
    for name,rec in doc["models"].items():
        k,b = MODELS[name]
        require((rec["K"],rec["non_K"])==(k,b) and rec["energy_source"]==
                ("FDMNES_table" if k=="fdmnes" else "FEFF_native_omega"), "mixed model")
        groups = [rec[k] for k in ("below","gap","above")]
        require([r["rows"] for r in groups]==[113,30,285] and rec["near_edge"]["rows"]==428,
                "invalid PF windows")
        for key in ("mare","bias","mean_abs_log_error"):
            require(abs(sum(g["rows"]*g[key] for g in groups)/428-rec["near_edge"][key])<1.e-12,
                    "summary disagrees with slices")
        require(all(g["mare"]>=abs(g["bias"])-1.e-12 for g in groups), "invalid bias")
        subset = rec["between_PF_and_FEFF_zero"]
        rest = rec["outside_PF_and_FEFF_zero"]
        if subset and rest:
            share = subset["rows"]*subset["mare"]/428
            require(subset["rows"]+rest["rows"]==428 and abs(share-rec["between_mare_contribution"])<1.e-12
                    and abs(share+rest["rows"]*rest["mare"]/428-rec["near_edge"]["mare"])<1.e-12,
                    "inconsistent energy diagnostics")
    return True


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--atlas-root", required=True, type=Path)
    cli.add_argument("--work", required=True, type=Path)
    cli.add_argument("--points", type=Path, help="new private file directly under work")
    args = cli.parse_args()
    print(json.dumps(run(args.atlas_root,args.work,args.points),indent=2,allow_nan=False))


if __name__=="__main__":
    main()
