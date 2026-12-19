"""One central vacancy in an unchanged metal, fixed threshold and photon grid."""
import argparse
import json
from pathlib import Path
import numpy as np
from src import absorber as ab, atomic_foil, central_site, metal, angular_shell as ang, spinor
from . import adaptive_check as ac, crystal_check as cc, projected_check as pc
from . import beam_check, resolved_check as rc, paths_check as paths

fc = cc.fc
require = cc._require
KEYS = ('host', *ab.HOLES)
SCOPE = dict(cc.SCOPE,version='absorber/1',primary='d',host_change=False,
             fixed_atomic_threshold=True,compensation='spherical atomic density difference',
             rule='max(3,ceil(kR)+1)',sparse_reference_order=12,performance=None)


def better(runs):
    require(set(runs)==set(map(str,cc.SCANS)),'incomplete experiment set')
    return all(d['d'][part]['mare'] < d['host'][part]['mare']
               for d in (r['models'] for r in runs.values()) for part in ('whole','above'))


def _element(lib,a,e0,el,packet):
    env = metal.cell(a)
    u = np.arange(.125,160.,.25)
    energy = u+env.mu*fc.HARTREE_EV
    k,t,d = ang.match(lib,a,energy,rc.TOP,env)
    levels = ac.choose(k,env.radius,1)
    centers = {'host':(t,d)}
    fields = {'host':dict(sphere_electrons_delta=0.,jump_eV=0.,missing=0.,
                          total_electrons=float(a.Z),scf=a.raw_residual)}
    for key in ab.HOLES:
        state = ab.charge(a,key)
        center = ab.central(a,state,env)
        w,s,f = ang.match(lib,a,energy,rc.TOP,center)
        require(np.array_equal(k,w),'different exterior momentum')
        centers[key] = (s,f)
        fields[key] = dict(sphere_electrons_delta=center.charge_change,
                           jump_eV=float(center.field(center.radius)*fc.HARTREE_EV),
                           missing=state.core_hole,total_electrons=float(state.charges.sum()),
                           scf=state.raw_residual)
    solver = central_site.Solver(a.Z,rc.TOP)
    out = solver.solve(k,t,centers,levels)
    # Use the ten historical comparison energies per element without
    # inspecting the measured signals to choose points.
    mask = ac.used(u)
    require(int(mask.sum())==10,'changed angular audit')
    cut = lambda table: {j:w[mask] for j,w in table.items()}
    test = solver.solve(k[mask],cut(t),{q:(cut(s),cut(f)) for q,(s,f) in centers.items()},
                        np.full(10,rc.TOP,dtype=int))
    host = np.asarray(packet[el]['values'])[np.arange(len(u)),levels-3]
    difference = float(np.max(abs(out['host']['values']/host-1.)))
    for key,v in out.items():
        ref = test[key]
        fields[key].update(
            max_residual=float(max(max(v['residual']),max(ref['residual']))),
            max_flux=float(max(max(v['flux']),max(ref['flux']))),
            sparse_fixed_rel=float(max(abs(v['values'][mask]/ref['values']-1.))),
            max_strength_change=float(max(abs(v['values']/out['host']['values']-1.))))
    meta = dict(fields=fields,host_max_rel=difference,threshold_eV=e0)
    return {q:r['values'] for q,r in out.items()},meta


def run(root,*,points=None):
    rows,sources = beam_check._inputs(root)
    inputs = {i:{'near_edge':(*v['near_edge'][:2],None)} for i,v in rows.items()}
    packet = rc.reference()
    physics,curves = {},{key:{} for key in KEYS}
    with spinor.build_kernel() as lib:
        for el,z in cc.ELEMENTS.items():
            a,e0,_ = atomic_foil.threshold_scf(z)
            context = cc._bare(lib,a,e0,cc._energies(inputs,el))
            values,physics[el] = _element(lib,a,e0,el,packet)
            for name,arr in values.items():
                curves[name][el] = pc._curve(lib,a,e0,context,arr)
    predictions = {key:pc._predict(inputs,v,'plus') for key,v in curves.items()}
    runs,views = {},{}
    for scan in cc.SCANS:
        idx = str(scan)
        el = 'Zr' if scan==3951 else 'Nb'
        x,_,y = rows[scan]['near_edge']
        trace = {key:v[idx]['prediction'] for key,v in predictions.items()}
        models = {key:cc.scores(x,np.array(pred),y,paths.EDGE[el],physics[el]['threshold_eV'])
                  for key,pred in trace.items()}
        runs[idx] = dict(element=el,models=models)
        views[idx] = dict(energy_eV=x.tolist(),observed=y.tolist(),predictions=trace)
    report = dict(SCOPE,runs=runs,physics=physics,all_improved=better(runs),
                  input_sha256={k:v['sha256'] for k,v in sources.items()})
    verify(report)
    if points:
        rc._save(points,views)
    return report


def verify(d):
    old = paths._saved('resolved')
    rule = paths._saved('adaptive')
    require(set(d)==set(SCOPE)|{'input_sha256','runs','physics','all_improved'}
            and all(type(d[k]) is type(v) and d[k]==v for k,v in SCOPE.items())
            and d['input_sha256']==old['input_sha256'] and set(d['physics'])==set(cc.ELEMENTS)
            and d['all_improved'] is better(d['runs']),'invalid scope or inference')
    for el,m in d['physics'].items():
        require(set(m)=={'fields','host_max_rel','threshold_eV'} and 0.<=m['host_max_rel']<1.e-8
                and abs(m['threshold_eV']-paths._saved('metal')['physics'][el]['threshold_eV'])<1.e-6
                and set(m['fields'])==set(KEYS),'different threshold, host or compensation')
        for key,v in m['fields'].items():
            require(set(v)=={'sphere_electrons_delta','jump_eV','missing','total_electrons','scf',
                             'max_residual','max_flux','sparse_fixed_rel','max_strength_change'}
                    and np.isfinite(list(v.values())).all()
                    and abs(v['total_electrons']-cc.ELEMENTS[el]+(key=='ion'))<1.e-7
                    and v['missing']==dict(host=0.,d=1.,half=.5,p=1.,ion=1.)[key]
                    and abs(v['sphere_electrons_delta'])<1.
                    and 0.<=v['sparse_fixed_rel'] and 0.<=v['max_strength_change']
                    and all(0.<=v[t]<1.e-8 for t in ('scf','max_residual','max_flux')),
                    'invalid central diagnostics')
            if key=='host':
                require(v['max_strength_change']==v['sphere_electrons_delta']==v['jump_eV']==0.
                        and abs(v['sparse_fixed_rel']-rule['physics'][el]['plus']['sparse']['maximum'])<1.e-8,
                        'host control changed')
    for idx,r in d['runs'].items():
        ref = old['runs'][idx]
        require(r['element']==ref['element'] and set(r['models'])==set(KEYS)
                and abs(r['models']['host']['whole']['mare']-rule['runs'][idx]['plus']['mare'])<1.e-9,
                'different reference or scan')
        for name,m in r['models'].items():
            require(set(m)=={'whole','log_step',*paths.BANDS} and np.isfinite(m['log_step']),
                    'bad score support')
            for k in ('whole',*paths.BANDS):
                s = m[k]
                require(set(s)=={'rows','mare','bias','mean_abs_log_error'}
                        and s['rows']==ref['models']['l12'][k]['rows']
                        and type(s['rows']) is int and s['mean_abs_log_error']>=0.
                        and s['mare']>=0. and s['mare']+1.e-13>=abs(s['bias'])
                        and np.isfinite(list(s.values())).all(),'unphysical scores')
            for k in ('mare','bias','mean_abs_log_error'):
                weighted = sum(m[t]['rows']*m[t][k] for t in paths.BANDS)/m['whole']['rows']
                require(abs(weighted-m['whole'][k])<1.e-10,'nonadditive scores')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--atlas-root',type=Path,required=True)
    parser.add_argument('--local-points',type=Path)
    parser.add_argument('--output',type=Path,required=True)
    opts = parser.parse_args()
    report = run(opts.atlas_root,points=opts.local_points)
    with opts.output.open('x') as f:
        print(json.dumps(report,indent=2,allow_nan=False),file=f)
