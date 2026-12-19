"""Paired cold-process timings through prediction files on six revealed scans."""
import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import resource
from statistics import median
import subprocess
import sys
import time

import numpy as np
import scipy

from src import angular_shell as ang, projected_shell as ps, atomic_foil, metal, spinor
from . import adaptive_check as ac, beam_check, crystal_check as cc, paths_check as paths
from . import resolved_check as rc

ROOT,fc = paths.ROOT,cc.fc
_require = cc._require
MODES = ('angular','projected')
THREADS = {k:'1' for k in ('OMP_NUM_THREADS','VECLIB_MAXIMUM_THREADS','OPENBLAS_NUM_THREADS',
                           'MKL_NUM_THREADS','BLIS_NUM_THREADS','NUMEXPR_NUM_THREADS')}
SCOPE = dict(version='projected-cold/1',development_only=True,independent_validation=False,
             fit_to_experiment=False,eligible_for_material_ranking=False,
             task='two-shell elastic metal, Nb and Zr, native near-edge predictions',
             scans=6,native_rows=2608,theory_points=1280,rule='max(3,ceil(kR)+1)',
             reference_lmax=12,shift_eV=0.,precomputed_child_input=False,
             fresh_process=True,cold_filesystem=False,dedicated_host=False,
             compile_timed=True,file_fsync_timed=True,postprocessing_timed=False,
             same_order_limit=1.e-8,raw_limit=.005,readout_limit=.001)
SOURCES = (['native/spinor.cpp']+
           ['src/'+name+'.py' for name in ('angular_shell','projected_shell','atom','atomic_foil',
            'atomic_photo','foil_cluster','hydrogen','metal','rel_atom','scattering','spinor')]+
           ['experiments/'+name+'.py' for name in ('projected_check','adaptive_check','beam_check',
            'crystal_check','paths_check','resolved_check','niobium','zirconium','foils_check',
            'pf_inputs','pf_main','fast_pf')])
STAGES = ('read_s','compile_s','threshold_and_background_s','radial_s','scatter_s','detector_s')


def relative(actual,reference):
    a,b = np.asarray(actual,float),np.asarray(reference,float)
    _require(a.ndim==1 and a.shape==b.shape and a.size and np.isfinite([a,b]).all()
             and min(a)>0. and min(b)>0.,'incomplete or nonpositive response')
    return float(max(abs(a/b-1.)))


def order(pairs):
    _require(type(pairs) is int and 1<=pairs<=10,'invalid pair count')
    return tuple(m for i in range(pairs) for m in (MODES if i%2==0 else MODES[::-1]))


def stats(samples):
    _require(tuple(s['mode'] for s in samples)==order(len(samples)//2),'not alternating pairs')
    summary = {}
    for mode in MODES:
        rows = [r for r in samples if r['mode']==mode]
        summary[mode] = {k:median(r[k] for r in rows) for k in ('wall_s','cpu_s','peak_rss_bytes')}
        summary[mode]['wall_range_s'] = [f(r['wall_s'] for r in rows) for f in (min,max)]
    ratios = []
    for i in range(0,len(samples),2):
        x = {r['mode']:r['wall_s'] for r in samples[i:i+2]}
        ratios.append(x['angular']/x['projected'])
    return dict(summary,paired_ratios=ratios,median_paired_ratio=median(ratios),
                ratio_of_medians=summary['angular']['wall_s']/summary['projected']['wall_s'])


def solve(mode,z,k,t,d,levels):
    """Exactly one cutoff per point, even with the nested angular reference."""
    _require(mode in MODES,'unknown solver')
    if mode=='projected':
        return ps.Solver(z,int(max(levels))).solve(k,t,d,levels)
    out = {x:np.empty_like(k) for x in ('values','residual','flux')}
    for level in np.unique(levels):
        L = int(level)
        op = ang.Shells(z,L)
        for i in np.flatnonzero(levels==L):
            y = op.solve(k[i],{j:t[j][i] for j in op.channels},
                         {j:v[i] for j,v in d.items()},low=L)
            for key,values in out.items():
                values[i] = y[key][0]
        del op
    return out


def _curve(lib,a,e0,context,values):
    """K lifetime plus unchanged outer shells. PF transfer stays isolated."""
    edges = fc.cells()
    mid = .5*(edges[1:]+edges[:-1])
    tail = fc.isolated(lib,a,e0,mid[640:])
    curves = {}
    for name,b in context.items():
        strength = values if name=='near' else fc.isolated(lib,a,e0,mid[:640])
        slots = b['slots']
        x = b['e'][slots]
        sigma = fc.cross_section(x,fc.broaden(x-e0,edges,np.r_[strength,tail],fc.FWHM[a.Z]))
        curves[name] = (x,b['e'],{'plus':b['background'][slots]+sigma})
    return curves


def _predict(rows,curves,key):
    predictions = {}
    for scan in cc.SCANS:
        x,b,_ = rows[scan]['near_edge']
        el = 'Zr' if scan==3951 else 'Nb'
        ratio = cc._transmission(curves,scan,el,key,x)
        if scan==3639:
            ratio /= cc._transmission(curves,scan,'Zr',key,x)
        predictions[str(scan)] = dict(energy_eV=x.tolist(),prediction=(b*ratio).tolist())
    return predictions


def _guard(event,args):
    # A testable guard against inadvertent replay of a previous result.
    if event=='open' and isinstance(args[0],(str,bytes)):
        f = Path(os.fsdecode(args[0])).resolve()
        if any(f.is_relative_to(x) for x in (ROOT/'results',ROOT/'fixtures',ROOT.parents[1]/'studies')):
            raise RuntimeError('timed workers cannot open saved research data')


def _write(path,data):
    with path.open('x',encoding='utf-8') as f:
        json.dump(data,f,allow_nan=False)
        f.flush()
        os.fsync(f.fileno())


def worker(root,mode,path):
    """No cached strengths, thresholds, prior simulations or observed-score feedback."""
    _require(not path.resolve().is_relative_to(ROOT.parent),'private output outside repository')
    sys.addaudithook(_guard)
    timings = dict.fromkeys(STAGES,0.)
    curves,physics = {},{}
    start = time.perf_counter()
    rows,sources = beam_check._inputs(root)
    # Drop every observed output before the calculation and serialization.
    rows = {i:{'near_edge':(*r['near_edge'][:2],None)} for i,r in rows.items()}
    timings['read_s'] = time.perf_counter()-start
    start = time.perf_counter()
    with spinor.build_kernel() as lib:
        timings['compile_s'] = time.perf_counter()-start
        for el,z in cc.ELEMENTS.items():
            start = time.perf_counter()
            a,e0,_ = atomic_foil.threshold_scf(z)
            env = metal.cell(a)
            context = cc._bare(lib,a,e0,cc._energies(rows,el))
            timings['threshold_and_background_s'] += time.perf_counter()-start
            start = time.perf_counter()
            energy = np.arange(.125,160.,.25)+env.mu*fc.HARTREE_EV
            k,t,d = ang.match(lib,a,energy,rc.TOP,env)
            cut = ac.choose(k,env.radius,1)
            timings['radial_s'] += time.perf_counter()-start
            start = time.perf_counter()
            result = solve(mode,z,k,t,d,cut)
            timings['scatter_s'] += time.perf_counter()-start
            physics[el] = dict(threshold_eV=e0,orders=cut.tolist(),
                               **{key:v.tolist() for key,v in result.items()})
            start = time.perf_counter()
            curves[el] = _curve(lib,a,e0,context,result['values'])
            timings['detector_s'] += time.perf_counter()-start
    start = time.perf_counter()
    preds = _predict(rows,curves,'plus')
    timings['detector_s'] += time.perf_counter()-start
    _write(path,dict(mode=mode,stages=timings,physics=physics,predictions=preds,
                     input_sha256={k:v['sha256'] for k,v in sources.items()}))


def _process(root,mode,path):
    from .fast_pf import _ticks
    command = [sys.executable,'-B','-m','experiments.projected_check','--worker',mode,
               '--atlas-root',str(root),'--payload',str(path)]
    env = dict(os.environ,**THREADS,PYTHONHASHSEED='0',PYTHONDONTWRITEBYTECODE='1')
    begin = datetime.now(timezone.utc).isoformat()
    ticks,idle = _ticks()
    start = time.perf_counter()
    child = subprocess.Popen(command,cwd=ROOT,env=env)
    _,status,usage = os.wait4(child.pid,0)
    seconds = time.perf_counter()-start
    child.returncode = os.waitstatus_to_exitcode(status)
    _require(child.returncode==0,'timed child failed')
    after,idle_after = _ticks()
    rss = int(usage.ru_maxrss)*(1 if sys.platform=='darwin' else 1024)
    data = json.loads(path.read_bytes())
    _require(data['mode']==mode,'wrong output')
    sample = dict(mode=mode,started_utc=begin,wall_s=seconds,peak_rss_bytes=rss,
                  cpu_s=usage.ru_utime+usage.ru_stime,stages=data['stages'],
                  host_busy_fraction=1.-(idle_after-idle)/(after-ticks),
                  load_average_1min=os.getloadavg()[0],output_sha256=sha256(path.read_bytes()).hexdigest())
    return data,sample


def _reference(root):
    """Parent only, outside wall timing. Rebuild both detector references."""
    rows,sources = beam_check._inputs(root)
    packet = rc.reference()
    curves,physics = {},{}
    with spinor.build_kernel() as lib:
        for el in cc.ELEMENTS:
            choices,_ = ac.policy(packet,el)
            rules = {name:choices[name] for name in ('plus','fixed')}
            curves[el],_ = rc._curves(lib,rows,el,packet,choices=rules)
            m = np.asarray(packet[el]['values'])
            physics[el] = (rules['plus'],m[np.arange(640),rules['plus']-3],m[:,-1])
    return dict(rows=rows,physics=physics,plus=_predict(rows,curves,'plus'),
                fixed=_predict(rows,curves,'fixed'),inputs={k:v['sha256'] for k,v in sources.items()})


def grade(data,reference):
    _require(data['input_sha256']==reference['inputs'] and set(data['physics'])==set(cc.ELEMENTS)
             and set(data['predictions'])==set(reference['plus']),'missing prediction')
    physics,runs = {},{}
    for el,item in data['physics'].items():
        cut,plus,fixed = reference['physics'][el]
        _require(np.array_equal(cut,item['orders']) and all(np.shape(item[k])==(640,) and
                 np.isfinite(item[k]).all() and min(item[k])>=0 for k in ('flux','residual')),
                 'mismatched energy cutoffs or invalid diagnostic')
        physics[el] = dict(threshold_eV=item['threshold_eV'],
            order_counts=np.bincount(cut,minlength=13)[3:].tolist(),
            max_flux=max(item['flux']),max_residual=max(item['residual']),
            same_order_rel=relative(item['values'],plus),fixed12_rel=relative(item['values'],fixed))
    for scan in cc.SCANS:
        key = str(scan)
        x,_,y = reference['rows'][scan]['near_edge']
        row = data['predictions'][key]
        _require(np.array_equal(x,row['energy_eV']) and np.all(np.isfinite(y)&(y>0.)),
                 'different native grid or invalid observation')
        value = np.asarray(row['prediction'])
        runs[key] = dict(rows=len(x),same_order_rel=relative(value,reference['plus'][key]['prediction']),
                         fixed12_rel=relative(value,reference['fixed'][key]['prediction']),
                         mare=float(np.mean(abs(value/y-1.))))
    return dict(physics=physics,runs=runs)


def _machine():
    compiler = subprocess.check_output([os.environ.get('CXX','c++'),'--version'],text=True)
    cpu = platform.processor() or platform.machine()
    if sys.platform=='darwin':
        cpu = subprocess.check_output(['sysctl','-n','machdep.cpu.brand_string'],text=True).strip()
    return dict(system=platform.system(),release=platform.release(),architecture=platform.machine(),
                cpu=cpu,logical_cpus=os.cpu_count(),python=platform.python_version(),
                numpy=np.__version__,scipy=scipy.__version__,compiler=compiler.splitlines()[0],threads=THREADS)


def _source():
    return {p:sha256((ROOT/p).read_bytes()).hexdigest() for p in SOURCES}


def run(root,work,pairs=3):
    root,work = Path(root).resolve(),Path(work).resolve()
    _require(not work.is_relative_to(ROOT.parent),'work folder must be outside the repository')
    work.mkdir(parents=True,exist_ok=False)
    samples = []
    origin = _source()
    machine = _machine()
    reference = None
    for i,mode in enumerate(order(pairs)):
        data,sample = _process(root,mode,work/f'{i+1}-{mode}.json')
        print(f'{i+1} {mode} {sample["wall_s"]:.3f} s, {sample["peak_rss_bytes"]/1.e6:.1f} MB',
              file=sys.stderr,flush=True)
        if reference is None:
            reference = _reference(root)
        sample.update(grade(data,reference))
        samples.append(sample)
        if i%2:
            _require(origin==_source(),'source changed during the benchmark')
            report = dict(SCOPE,samples=samples,summary=stats(samples),environment=machine,
                          input_sha256=reference['inputs'],source_sha256=origin,
                          elastic_sha256=sha256((ROOT/'fixtures/elastic.json').read_bytes()).hexdigest())
            verify(report)
            _write(work/f'pair-{(i+1)//2}.json',report)
    return report


def verify(report):
    """Public arithmetic and trace checks only. Does not time or read raw data."""
    json.dumps(report,allow_nan=False)
    _require(set(report)==set(SCOPE)|{'samples','summary','environment','source_sha256',
                                     'input_sha256','elastic_sha256'}
             and all(type(report[k]) is type(v) and report[k]==v for k,v in SCOPE.items()),
             'changed cold timing protocol')
    packet = rc.reference()
    adaptive = paths._saved('adaptive')
    metal_ref = paths._saved('metal')['physics']
    digest = sha256((ROOT/'fixtures/elastic.json').read_bytes()).hexdigest()
    def valid_hash(x):
        return isinstance(x,str) and len(x)==64 and all(c in '0123456789abcdef' for c in x)
    _require(report['elastic_sha256']==digest and report['input_sha256']==adaptive['input_sha256']
             and set(report['source_sha256'])==set(SOURCES)
             and all(valid_hash(x) for x in report['source_sha256'].values()),'changed provenance')
    machine = report['environment']
    _require(set(machine)=={'system','release','architecture','cpu','logical_cpus','python',
             'numpy','scipy','compiler','threads'} and machine['threads']==THREADS
             and machine['logical_cpus']>0 and all(machine.values()),'missing machine details')
    controls = {el:ac.policy(packet,el)[1]['plus'] for el in cc.ELEMENTS}
    for s in report['samples']:
        _require(set(s)=={'mode','started_utc','wall_s','peak_rss_bytes','cpu_s','stages',
                 'host_busy_fraction','load_average_1min','output_sha256','physics','runs'}
                 and s['mode'] in MODES and min(s['wall_s'],s['cpu_s'],s['peak_rss_bytes'])>0.
                 and set(s['stages'])==set(STAGES) and min(s['stages'].values())>0.
                 and sum(s['stages'].values())<=s['wall_s'] and 0.<=s['host_busy_fraction']<=1.
                 and s['load_average_1min']>=0. and valid_hash(s['output_sha256'])
                 and datetime.fromisoformat(s['started_utc']).tzinfo is not None,
                 'incomplete process timing')
        _require(set(s['physics'])==set(controls) and set(s['runs'])==set(adaptive['runs'])
                 and sum(x['rows'] for x in s['runs'].values())==SCOPE['native_rows'],'wrong scan scope')
        for el,p in s['physics'].items():
            c = controls[el]
            delta = max(c['new']['maximum'],c['sparse']['maximum'])
            _require(set(p)=={'threshold_eV','order_counts','max_flux','max_residual',
                     'same_order_rel','fixed12_rel'} and p['order_counts']==c['order_counts']
                     and abs(p['threshold_eV']-metal_ref[el]['threshold_eV'])<1.e-6
                     and 0.<=p['same_order_rel']<SCOPE['same_order_limit']
                     and 0.<=p['fixed12_rel']<=SCOPE['raw_limit']
                     and abs(p['fixed12_rel']-delta)<=p['same_order_rel']*(1.+delta)+1.e-12
                     and 0.<=p['max_flux']<1.e-8 and 0.<=p['max_residual']<1.e-8,
                     'solver diagnostics or angular response changed')
        for key,row in s['runs'].items():
            ref = adaptive['runs'][key]['plus']
            _require(set(row)=={'rows','same_order_rel','fixed12_rel','mare'}
                     and row['rows']==ref['rows'] and row['mare']>=0.
                     and 0.<=row['same_order_rel']<SCOPE['same_order_limit']
                     and 0.<=row['fixed12_rel']<=SCOPE['readout_limit']
                     and abs(row['fixed12_rel']-ref['maximum'])<SCOPE['same_order_limit']
                     and abs(row['mare']-ref['mare'])<SCOPE['same_order_limit'],
                     'detector predictions or experimental errors changed')
    _require(report['summary']==stats(report['samples']),'changed paired timing summary')
    return True


if __name__=='__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ('atlas-root','work','payload','output','verify'):
        cli.add_argument('--'+name,type=Path)
    cli.add_argument('--worker',choices=MODES)
    cli.add_argument('--pairs',type=int,default=3)
    args = cli.parse_args()
    if args.worker:
        worker(args.atlas_root,args.worker,args.payload)
    elif args.verify:
        verify(json.loads(args.verify.read_bytes()))
        print('Cold-process evidence checks passed without experimental data.')
    elif args.atlas_root and args.work:
        result = run(args.atlas_root,args.work,args.pairs)
        text = json.dumps(result,indent=2,allow_nan=False)+'\n'
        if args.output:
            with args.output.open('x') as f:
                f.write(text)
        else:
            print(text,end='')
    else:
        cli.error('provide --atlas-root and a new --work folder, or --verify')
