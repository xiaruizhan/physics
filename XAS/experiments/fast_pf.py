"""Cold-process full-chain benchmark for the previously revealed PF main arm."""
import argparse
from contextlib import nullcontext
import ctypes as ct
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import resource
import statistics
import subprocess
import sys
import tempfile
import time
from unittest.mock import patch

import numpy as np
import scipy
from src import atomic_foil, fast_foil, spinor
from experiments import pf_main, pf_inputs

LIMITS = {"threshold_eV": 2.e-5, "section_rel": 2.e-5, "predicted_rel": 2.e-5,
          "mare_shift": 2.e-6, "extra_energy_rel": 2.e-5}


def max_rel(actual, ref):
    actual, ref = np.asarray(actual), np.asarray(ref)
    if (actual.shape != ref.shape or not actual.size or not np.isfinite(actual).all() or
            not np.isfinite(ref).all() or not np.all(actual > 0.) or not np.all(ref > 0.)):
        raise ValueError("different supports or nonpositive predictions")
    return float(np.max(np.abs(actual/ref - 1.)))


def require_accuracy(values):
    if set(values) != set(LIMITS) or any(not 0. <= values[k] <= tol for k, tol in LIMITS.items()):
        raise ValueError("numerical validation failed")


VERSION = "PF-main-cold/1"
ROOT = Path(__file__).resolve().parents[1]
THREAD_ENV = {v: "1" for v in ("OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "OMP_NUM_THREADS",
                                "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS", "BLIS_NUM_THREADS")}
ORDER = ("baseline", "fast", "fast", "baseline")*5
SOURCES = ("src/fast_foil.py", "native/fast_foil.cpp", "src/atomic_foil.py", "native/spinor.cpp",
           "src/spinor.py", "src/rel_atom.py", "src/atom.py", "experiments/pf_main.py",
           "experiments/pf_inputs.py", "experiments/fast_pf.py", "src/atomic_photo.py", "src/hydrogen.py")


def worker(root, path, mode):
    """One child, two atoms. No packet, measurements or results from prior runs."""
    accelerated = mode == "fast"
    lib = fast_foil.load_library(path, fast=accelerated)
    timings, spectra = {}, {}
    scf = fast_foil.threshold if accelerated else atomic_foil.threshold_scf

    def timed_scf(*args):
        begin = time.perf_counter()
        result = scf(*args)
        timings["scf_s"] = timings.get("scf_s", 0.) + time.perf_counter()-begin
        return result

    def sections(z, windows, energies):
        begin = time.perf_counter()
        if accelerated:
            sigma, diagnostic = fast_foil.sections(lib, z, windows["near_edge"], energies["near_edge"])
        else:
            # The reference uses its original threshold, interpolation and
            # continuum code, with the build context replaced by a prebuilt ABI.
            result, diagnostic = atomic_foil.sections_e1(z, windows, energies)
            sigma = result["near_edge"]
        timings["physics_s"] = timings.get("physics_s", 0.) + time.perf_counter()-begin
        spectra[str(z)] = sigma.tolist()
        return {"near_edge": sigma}, diagnostic

    with (patch.object(pf_main, "sections_e1", sections),
          patch.object(fast_foil if accelerated else atomic_foil,
                       "threshold" if accelerated else "threshold_scf", timed_scf),
          patch.object(spinor, "build_kernel", lambda: nullcontext(lib.xas_spinor_v1))):
        packet, _ = pf_main.predict(root)
    # Only the scored stage below can read the already revealed target I1.
    pred = packet["prediction"]
    i1 = pf_inputs.open_target(root)[pred["row_index"]]
    y = np.array(pred["predicted_I1"])
    scores = pf_main.metrics(y/i1 - 1.)
    # Equal work to encode the complete prediction/response in both children.
    record = dict(spectra=spectra, prediction=pred, scores=scores, physics=packet["physics"])
    encoded = pf_main.canonical(record)
    usage = resource.getrusage(resource.RUSAGE_SELF)
    metrics = dict(cpu_s=usage.ru_utime + usage.ru_stime,
                   peak_rss_MiB=usage.ru_maxrss/(1048576 if sys.platform == "darwin" else 1024),
                   scf_s=timings["scf_s"], continuum_s=timings["physics_s"]-timings["scf_s"])
    sys.stdout.buffer.write(encoded + b"\n" + pf_main.canonical(metrics))


def _ticks():
    """Sample operating system CPU ticks, including our own child process."""
    if sys.platform == "darwin":
        system = ct.CDLL(None)
        system.mach_host_self.restype = ct.c_uint
        handle = system.mach_host_self()
        values = (ct.c_uint*4)()
        count = ct.c_uint(4)
        if system.host_statistics(handle, 3, values, ct.byref(count)) != 0 or count.value != 4:
            raise RuntimeError("system CPU counters unavailable")
        return sum(values), values[2]
    with open("/proc/stat", encoding="ascii") as f:
        values = list(map(int, f.readline().split()[1:9]))
    return sum(values), values[3]+values[4]


def _process(root, path, mode, folder):
    env = dict(os.environ, **THREAD_ENV, PYTHONHASHSEED="0", TMPDIR=str(folder))
    args = [sys.executable, "-B", "-m", "experiments.fast_pf", "--worker", mode,
            "--atlas-root", str(Path(root).resolve()), "--lib", str(path)]
    before, idle1 = _ticks()
    start = time.perf_counter()
    blob = subprocess.check_output(args, env=env, cwd=ROOT)
    elapsed = time.perf_counter()-start
    after, idle2 = _ticks()
    rec, stats = map(json.loads, blob.splitlines())
    stats.update(mode=mode, wall_s=elapsed, load_average_1min=os.getloadavg()[0],
                 host_busy_fraction=1.-(idle2-idle1)/(after-before))
    return rec, stats


def _compare(fast, baseline):
    a, b = fast["prediction"], baseline["prediction"]
    if set(a) != set(b) or any(a[k] != b[k] for k in ("row_index", "energy_eV", "no_contrast_I1")):
        raise ValueError("PF native input changed")
    if len(a["row_index"]) != 428 or any(s["scores"]["rows"] != 428 for s in (fast, baseline)):
        raise ValueError("incomplete foil prediction")
    if any(row["non_K_interpolation_max_relative_error"]["near_edge"] >= 1.e-4
           for s in (fast, baseline) for row in s["physics"].values()):
        raise ValueError("non-K interpolation did not pass")
    return dict(
        threshold_eV=max(abs(fast["physics"][el]["delta_scf_eV"] -
                             baseline["physics"][el]["delta_scf_eV"]) for el in ("Nb", "Zr")),
        section_rel=max(max_rel(fast["spectra"][n], baseline["spectra"][n]) for n in ("40", "41")),
        predicted_rel=max_rel(a["predicted_I1"], b["predicted_I1"]),
        mare_shift=abs(fast["scores"]["mare"]-baseline["scores"]["mare"]))


def _offgrid(libs):
    """Independent diagnostic after timing. Neither query nor values are used by the solver."""
    from src import rel_atom
    lo, hi = pf_main.RANGE
    # Irrational interior offsets exclude both the fitting and uniform check nodes.
    x = lo + (hi-lo)*(np.arange(17)+np.sqrt(2.)/3)/17.
    native = fast_foil.load_library(libs["fast"], fast=True)
    baseline = fast_foil.load_library(libs["baseline"], fast=False).xas_spinor_v1
    output = {}
    for z in (40, 41):
        a, onset, _ = atomic_foil.threshold_scf(z)
        truth = (spinor.partial(baseline, a, "1s1/2", x, onset) +
                 sum(spinor.outer_shells(baseline, a, x).values()))
        trial, _ = fast_foil.sections(native, z, pf_main.RANGE, x)
        output[str(z)] = max_rel(trial, truth)
    rel_atom._starting_atom.cache_clear()
    return output


def _stats(rows):
    stats = {}
    for mode in ("baseline", "fast"):
        selected = [r for r in rows if r["mode"] == mode]
        stats[mode] = {key: statistics.median(r[key] for r in selected)
                       for key in ("wall_s", "cpu_s", "scf_s", "continuum_s", "peak_rss_MiB",
                                   "host_busy_fraction", "load_average_1min")}
        stats[mode]["wall_range_s"] = [min(r["wall_s"] for r in selected),
                                       max(r["wall_s"] for r in selected)]
    stats["wall_speedup"] = stats["baseline"]["wall_s"]/stats["fast"]["wall_s"]
    stats["paired_speedups"] = []
    for i in range(0, len(rows), 2):
        pair = {r["mode"]: r["wall_s"] for r in rows[i:i+2]}
        stats["paired_speedups"].append(pair["baseline"]/pair["fast"])
    stats["median_paired_speedup"] = statistics.median(stats["paired_speedups"])
    stats["faster_pairs"] = sum(r > 1. for r in stats["paired_speedups"])
    return stats


def run(root):
    """Ten AB/BA pairs. A new interpreter and library mapping on every invocation."""
    start = datetime.now(timezone.utc).isoformat()
    measurements, residuals, scores = [], [], {}
    replies = {}
    with tempfile.TemporaryDirectory(dir=fast_foil.scratch()) as tmp:
        folder = Path(tmp).resolve()
        libs = fast_foil.compile_libraries(folder)
        # Load each generic library once in the *parent*, without data or a
        # calculation. Both timed variants still dlopen in a new process.
        for k, lib in libs.items():
            fast_foil.load_library(lib, fast=k == "fast")
        for i, mode in enumerate(ORDER):
            answer, stats = _process(root, libs[mode], mode, folder)
            measurements.append(stats)
            replies[mode] = answer
            scores[mode] = answer["scores"]
            if i % 2:
                residuals.append(_compare(replies["fast"], replies["baseline"]))
            print(f'{i+1}/{len(ORDER)} {mode} {stats["wall_s"]:.3f} s', file=sys.stderr, flush=True)
        offgrid = _offgrid(libs)
    accuracy = {key: max(d[key] for d in residuals) for key in residuals[0]}
    accuracy["extra_energy_rel"] = max(offgrid.values())
    compiler = subprocess.check_output([os.environ.get("CXX", "c++"), "--version"], text=True)
    cpu = platform.processor()
    if sys.platform == "darwin":
        cpu = subprocess.check_output(["sysctl", "-n", "machdep.cpu.brand_string"], text=True).strip()
    report = dict(
        version=VERSION, started_utc=start, rows=428, task="KEK-PF 3639 main arm with Zr 3640",
        model="RLDA-E1-neutral-DeltaSCF/all", is_feff_benchmark=False, uses_saved_prediction=False,
        eligible_for_material_ranking=False, development_only=True, results_are_post_reveal=True,
        cold_process=True, cold_disk_cache=False, both_libraries_precompiled=True,
        environment=dict(system=platform.system(), release=platform.release(), cpu=cpu,
                         architecture=platform.machine(), logical_cpus=os.cpu_count(),
                         python=platform.python_version(), numpy=np.__version__, scipy=scipy.__version__,
                         compiler=compiler.splitlines()[0], flags=fast_foil.FLAGS, threads=THREAD_ENV),
        source_sha256={p: sha256((ROOT/p).read_bytes()).hexdigest() for p in SOURCES},
        limits=LIMITS, accuracy=accuracy, extra_energy_rel_by_Z=offgrid, scores=scores,
        samples=measurements, summary=_stats(measurements))
    verify(report)
    return report


def verify(report):
    """CI can check arithmetic and scope without trusting local machine timings as universal."""
    json.dumps(report, allow_nan=False)
    if (report["version"] != VERSION or report["rows"] != 428
            or any(report[k] is not False for k in ("is_feff_benchmark", "uses_saved_prediction",
                                                      "cold_disk_cache", "eligible_for_material_ranking"))
            or any(report[k] is not True for k in ("cold_process", "both_libraries_precompiled",
                                                     "development_only", "results_are_post_reveal"))
            or report["limits"] != LIMITS or report["environment"]["threads"] != THREAD_ENV):
        raise ValueError("incorrect PF performance scope")
    rows = report["samples"]
    if tuple(r["mode"] for r in rows) != ORDER or _stats(rows) != report["summary"]:
        raise ValueError("incorrect order or summary")
    if any(not (0. <= r["host_busy_fraction"] <= 1. and r["load_average_1min"] >= 0.
                and min(r["wall_s"], r["cpu_s"], r["scf_s"], r["continuum_s"], r["peak_rss_MiB"]) > 0.
                and r["scf_s"] + r["continuum_s"] <= r["wall_s"]) for r in rows):
        raise ValueError("invalid process measurements")
    require_accuracy(report["accuracy"])
    if set(report["source_sha256"]) != set(SOURCES) or any(len(digest) != 64 for digest in report["source_sha256"].values()):
        raise ValueError("incomplete implementation identifiers")
    if (set(report["extra_energy_rel_by_Z"]) != {"40", "41"}
            or max(report["extra_energy_rel_by_Z"].values()) != report["accuracy"]["extra_energy_rel"]):
        raise ValueError("off-grid validation inconsistent")
    scores = report["scores"]
    old = json.loads((ROOT/"results/pf-reveal.json").read_text())["scores"]["near_edge"]
    if (any(s["rows"] != 428 for s in scores.values())
            or abs(scores["baseline"]["mare"]-old["mare"]) > 1.e-8
            or abs(scores["fast"]["mare"]-scores["baseline"]["mare"]) > report["accuracy"]["mare_shift"]):
        raise ValueError("score not reproduced")
    return True


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--atlas-root", type=Path)
    cli.add_argument("--worker", choices=["baseline", "fast"])
    cli.add_argument("--lib", type=Path)
    cli.add_argument("--verify", type=Path)
    args = cli.parse_args()
    if args.worker:
        worker(args.atlas_root, args.lib, args.worker)
    elif args.verify:
        verify(json.loads(args.verify.read_text()))
        print("PF timing summary verified, no measurement files accessed.")
    elif args.atlas_root:
        print(json.dumps(run(args.atlas_root), indent=2, allow_nan=False))
    else:
        cli.error("--atlas-root or --verify required")
