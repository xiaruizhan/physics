"""Angular convergence of unbroadened strength and native foil predictions.

The full simulation is optional in CI. A local K-strength packet can replace
the expensive partial-wave solves during separate replay of the detector.
"""
import argparse
from hashlib import sha256
import json
import sys
from pathlib import Path

import numpy as np
from src import angular_shell as ang, atomic_foil, metal, spinor
from . import beam_check, crystal_check as cc, metal_check as mc, paths_check as paths

fc = cc.fc
_require = cc._require
TOP = 12
LEVELS = list(range(3,TOP+1))
MODELS = [f'l{n}' for n in LEVELS]+['metal_beam']
SCOPE = dict(mc.SCOPE,version='angular-flux/1',shells=2,lmax=TOP,step_eV=.25,
             ends_eV=[0.,160.],limits={'replay':1.e-6,'tail':.001},previous='metal/1')


def peak(y):
    y = np.asarray(y)
    _require(y.ndim==2 and all(y.shape) and np.isfinite(y).all() and np.all(y>0),'invalid set of orders')
    return np.max(abs(y/y[:,[-1]]-1.),axis=0).tolist()


def spectral(lib,a):
    env = metal.cell(a)
    u = np.arange(.125,160.,.25)
    k,t,d = ang.match(lib,a,u+env.mu*fc.HARTREE_EV,TOP,env)
    op = ang.Shells(a.Z,TOP)
    out = []
    for i,w in enumerate(k):
        p = op.solve(w,{j:v[i] for j,v in t.items()},{j:v[i] for j,v in d.items()})
        out.append(p)
        if not (i+1)%80:
            print('Z',a.Z,i+1,'/',len(u),file=sys.stderr,flush=True)
    return {key:np.stack([o[key] for o in out]).tolist() for key in ('values','residual','flux')}


def _curves(lib,rows,el,packet,*,choices=None):
    a,e0,_ = atomic_foil.threshold_scf(cc.ELEMENTS[el])
    context = cc._bare(lib,a,e0,cc._energies(rows,el))
    if el not in packet:
        packet[el] = spectral(lib,a)
    p = packet[el]
    _require(set(p)=={'values','residual','flux'} and all(np.shape(v)==(640,len(LEVELS))
             and np.isfinite(v).all() for v in p.values()),'incomplete angular solves')
    M = np.asarray(p['values'])
    check = dict(rows=len(M),peak_relative_change=peak(M),
                 max_residual=float(np.max(p['residual'])),max_flux_disagreement=float(np.max(p['flux'])))
    curves = {}
    edges = fc.cells()
    mid = (edges[1:]+edges[:-1])/2
    tail = fc.isolated(lib,a,e0,mid[640:])
    if 'transfer' in context:
        iso = np.r_[fc.isolated(lib,a,e0,mid[:640]),tail]
        b = context['transfer']
        slots = b['slots']
        u = b['e'][slots]
        sigma = b['background']+fc.cross_section(b['e'],fc.broaden(b['e']-e0,edges,iso,fc.FWHM[a.Z]))
        models = {name:sigma[slots] for name in (MODELS if choices is None else choices)}
        models['cluster_beam'] = sigma
        curves['transfer'] = (u,b['e'],models)
    b = context['near']
    u = b['e'][b['slots']]
    models = {}
    if choices is None:
        responses = {f'l{order}':M[:,idx] for idx,order in enumerate(LEVELS)}
    else:
        responses = {name:M[np.arange(len(M)),order-LEVELS[0]] for name,order in choices.items()}
    for key,value in responses.items():
        x = b['e'] if key==f'l{TOP}' else u
        broadened = fc.broaden(x-e0,edges,np.r_[value,tail],fc.FWHM[a.Z])
        f = fc.cross_section(x,broadened)
        if key==f'l{TOP}':
            models['cluster_beam'] = b['background']+f
            f = f[b['slots']]
        models[key] = b['background'][b['slots']]+f
    curves['near'] = (u,b['e'],models)
    return curves,check


def _save(path,obj):
    f = Path(path).resolve()
    _require(not f.is_relative_to(paths.ROOT.parent),'private views outside repository')
    with f.open('x') as stream:
        json.dump(obj,stream,allow_nan=False)


def run(root,*,cache=None,save=None,points=None,previous=None):
    rows,sources = beam_check._inputs(Path(root))
    prior = paths._saved('metal')
    if cache is not None:
        _require(save is None and set(cache)==set(cc.ELEMENTS),'partial or mixed replay')
    packet = {} if cache is None else cache
    curves,checks,runs,private = {},{},{},{}
    with spinor.build_kernel() as lib:
        for el in cc.ELEMENTS:
            curves[el],checks[el] = _curves(lib,rows,el,packet)
    if save is not None:
        _save(save,packet)
    _require(previous is not None and set(previous)==set(prior['runs']),'original local reference required')
    for scan in cc.SCANS:
        key = str(scan)
        el = prior['runs'][key]['element']
        x,b,y = rows[scan]['near_edge']
        e0 = prior['physics'][el]['threshold_eV']
        models,preds = {},{}
        for name in MODELS:
            q = 'cluster_beam' if name=='metal_beam' else name
            T = cc._transmission(curves,scan,el,q,x)
            if scan==3639:
                T = T/cc._transmission(curves,scan,'Zr',q,x)
            pred = preds[name] = b*T
            models[name] = cc.scores(x,pred,y,paths.EDGE[el],e0)
        delta = peak(np.column_stack([preds[name] for name in MODELS[:-1]]))
        old = previous[key]
        _require(np.array_equal(old['energy_eV'],x) and np.array_equal(old['observed'],y),'changed scan')
        repeat = {new:float(np.max(abs(preds[new]/old['predictions'][k]-1.)))
                  for new,k in [('l3','metal'),('l4','l4')]}
        runs[key] = dict(element=el,models=models,peak_relative_change=delta,
                         tail_stable=max(delta[-3:-1])<SCOPE['limits']['tail'],previous_max_rel=repeat)
        private[key] = dict(energy_eV=x.tolist(),observed=y.tolist(),
                            predictions={k:v.tolist() for k,v in preds.items()})
    result = dict(SCOPE,input_sha256={k:v['sha256'] for k,v in sources.items()},runs=runs,physics=checks)
    verify(result)
    if points is not None:
        _save(points,private)
    return result


def reference():
    raw = (paths.ROOT/'fixtures/elastic.json').read_bytes()
    _require(sha256(raw).hexdigest()=='d5750db871a744459ecfbcbdd00d992f1e3296c194fc1d57289148bd0e2cbdb5',
             'changed theoretical packet')
    return json.loads(raw)


def verify(doc):
    old = paths._saved('metal')
    def valid(a):
        return (len(a)==len(LEVELS) and np.all(np.isfinite(a)) and min(a)>=0 and a[-1]==0.)
    _require(set(doc)==set(SCOPE)|{'input_sha256','physics','runs'}
             and all(type(doc[k]) is type(v) and doc[k]==v for k,v in SCOPE.items())
             and doc['input_sha256']==old['input_sha256'] and set(doc['runs'])==set(old['runs'])
             and set(doc['physics'])==set(cc.ELEMENTS),'invalid evidence')
    packet = reference()
    for el,v in doc['physics'].items():
        _require(np.allclose(v['peak_relative_change'],peak(packet[el]['values']),rtol=1.e-5,atol=1.e-8),
                 'changed theoretical convergence')
        _require(v['rows']==640 and valid(v['peak_relative_change'])
                 and 0<=v['max_residual']<1.e-8 and 0<=v['max_flux_disagreement']<1.e-8,'failed numerical check')
    for key,row in doc['runs'].items():
        ref = old['runs'][key]
        a = row['peak_relative_change']
        _require(row['element']==ref['element'] and set(row['models'])==set(MODELS) and valid(a)
                 and row['tail_stable'] is (max(a[-3:-1])<SCOPE['limits']['tail'])
                 and set(row['previous_max_rel'])=={'l3','l4'}
                 and all(0<=x<SCOPE['limits']['replay'] for x in row['previous_max_rel'].values()),
                 'grading or solver agreement failed')
        for name,r in row['models'].items():
            for part in ('whole',*paths.BANDS):
                b = r[part]
                _require(b['rows']==ref['models']['metal'][part]['rows']
                         and np.isfinite(list(b.values())).all() and b['mare']>=abs(b['bias'])-1.e-12
                         and b['mean_abs_log_error']>=0. and np.isfinite(r['log_step']),'invalid score')
                if name!='metal_beam':
                    delta = a[LEVELS.index(int(name[1:]))]
                    ref12 = row['models']['l12'][part]
                    _require(all(abs(b[k]-ref12[k])<=delta*(1.+ref12['bias'])+1.e-11
                                 for k in ('mare','bias')) and delta<1. and
                             abs(b['mean_abs_log_error']-ref12['mean_abs_log_error'])<=-np.log1p(-delta)+1.e-11,
                             'angular score change exceeds the predicted signal change')
                if name in ('l3','l4'):
                    baseline = ref['models']['metal' if name=='l3' else name]
                    _require(all(abs(baseline[part][k]-b[k])<1.e-6
                                 for k in ('mare','bias','mean_abs_log_error')),'old solver disagreement')
            for f in ('mare','bias','mean_abs_log_error'):
                avg = sum(r[g]['rows']*r[g][f] for g in paths.BANDS)/r['whole']['rows']
                _require(abs(r['whole'][f]-avg)<1.e-11,'nonadditive metrics')


if __name__=='__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ['atlas-root','previous','save','local-points','output','cache']:
        cli.add_argument('--'+name,type=Path,required=name in ('atlas-root','previous'))
    args = cli.parse_args()
    result = run(args.atlas_root,cache=json.loads(args.cache.read_bytes()) if args.cache else None,
                 save=args.save,points=args.local_points,previous=json.loads(args.previous.read_bytes()))
    text = json.dumps(result,indent=2,allow_nan=False)+'\n'
    if args.output:
        with args.output.open('x') as f:
            f.write(text)
    else:
        print(text,end='')
