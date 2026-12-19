"""Numerical tests, interpolation controls and native Nb reference prediction."""
import argparse
from pathlib import Path
import json

import numpy as np
from numpy.polynomial.chebyshev import Chebyshev

from src.atomic_photo import HARTREE_EV
from src.spinor import partial, outer_shells, radius_mesh, gaussian_nodes, radial, build_kernel
from src.rel_atom import solve
from . import niobium, foils_check as foil

NEAR=(18935.6,19085.6)
KISSEL=0.01004476
SHELL='1s1/2'


def background(lib,atom):
    # Fixed Chebyshev interpolant. All non-K thresholds are far below this window.
    theta=np.pi*(np.arange(8)+.5)/8
    x=np.mean(NEAR)+(NEAR[1]-NEAR[0])*.5*np.cos(theta)
    direct=outer_shells(lib,atom,x)
    curve=Chebyshev.fit(x,sum(direct.values()),7,domain=NEAR)
    test=np.linspace(*NEAR,11)
    error=float(np.max(abs(curve(test)/sum(outer_shells(lib,atom,test).values())-1)))
    if error>1.e-4:
        raise ValueError('non-K interpolation rejected')
    return curve,error


def validate(lib,a,threshold):
    k=np.array([.04,.2,.8,1.,3.,6.])
    e=k*k/(np.hypot(1.,k/a.c)+1.)
    grid=radius_mesh(1.e-7,46.,k.max(),1.)
    r=gaussian_nodes(grid)
    zero=np.zeros_like(r)
    true=np.sqrt((2+e/a.c**2)/(np.pi*k))*16*k*k/(1+k*k)**3
    free=max(float(np.max(abs(abs(radial(lib,grid,zero,2*r*np.exp(-r),zero,0,
                                            kap,e,a.c))/true-1))) for kap in (1,-2))
    test=np.r_[threshold+np.array([.005,.06,.15,.9,4.,10.,55.,100.]),20000.]
    s=partial(lib,a,SHELL,test,threshold)
    b=outer_shells(lib,a,test)
    checks={}
    for key,atom,scale,end in [('half_step',a,.5,46.),('match_41',a,1.,41.),
                                ('double_atom_grid',solve(41,intervals=4800),1.,46.)]:
        ds=partial(lib,atom,SHELL,test,threshold,scale=scale,end=end)
        db=outer_shells(lib,atom,test,scale=scale,end=end)
        db_fixed=(db if a is atom else
                  {name:partial(lib,atom,name,test,-a.eigenvalues[name]*HARTREE_EV,scale=scale,end=end)
                   for name in b})
        checks[key]=dict(non_K_fixed_threshold=float(np.max(abs(sum(db_fixed.values())/sum(b.values())-1))),
                         K=float(np.max(abs(ds/s-1))),
                         non_K=float(np.max(abs(sum(db.values())/sum(b.values())-1))))
    ok=free<5.e-5 and all(v<.005 for d in checks.values() for v in d.values())
    return dict(passed=ok,free_max_rel=free,energy_eV=test.tolist(),sensitivities=checks,
                K_Mb=s.tolist(),non_K_Mb=sum(b.values()).tolist(),
                at_20_keV_Mb={k:float(v[-1]) for k,v in {SHELL:s,**b}.items()},
                comparison=dict(Kissel_K_Mb=KISSEL,relative=float(s[-1]/KISSEL-1)))


def model(lib,a,curve,levels,x,near):
    if near and (min(x)<NEAR[0] or max(x)>=NEAR[1]):
        raise ValueError('outside interpolation support')
    other=curve(x) if near else sum(outer_shells(lib,a,x).values())
    k=partial(lib,a,SHELL,x,levels['delta_scf_eV'])
    frozen=partial(lib,a,SHELL,x,levels['initial_eV'])
    return dict(frozen=frozen+other,ionized_k=k,ionized_all=k+other)


def run(levels,root=None,points=None):
    a=solve(41,intervals=2400)
    with build_kernel() as lib:
        curve,err=background(lib,a)
        numeric=validate(lib,a,levels['delta_scf_eV'])
        result=dict(version='xas-nb-spinor/1',scope='spherical neutral-field E1, independent orbitals',
                    eligible_for_material_ranking=False,fit_to_experiment=False,
                    frozen_current_gauge_ratio={str(w):float(((w-levels['delta_scf_eV']+
                        levels['initial_eV'])/w)**2) for w in [18985.6,20000.]},
                    K_frozen_eV=levels['initial_eV'],K_charged_eV=levels['delta_scf_eV'],
                    interpolation_max_rel=err,checks=numeric,passed=numeric['passed'] and err<1e-4)
        if root is None:
            return result
        if not result['passed']:
            raise ValueError('failed numerical validation')
        folder=Path(root)/'源数据/日本/nims_mdr_xdi'
        meta,(eb,_,b1,b2)=foil.read(folder,3920)
        data={key:foil.read(folder,key) for key in foil.REFERENCE}
        rows={str(k):{} for k in data}
        traces={str(k):{} for k in data}
        for group in ('near_edge','anchor_window'):
            all_x=np.unique(np.concatenate([e[niobium.select(e)[group]] for _,(e,*_) in data.values()]))
            sigmas=model(lib,a,curve,levels,all_x,group=='near_edge')
            for key,(h,(e,_,i1,i2)) in data.items():
                foil.transfer_guard(meta,h)
                mask=niobium.select(e)[group]
                x=e[mask]
                idx=np.searchsorted(all_x,x)
                if not np.array_equal(all_x[idx],x):
                    raise ValueError('unexpected energy substitution')
                rec=rows[str(key)][group]={}
                trace=traces[str(key)][group]=dict(energy_eV=x.tolist(),observed=i2[mask].tolist())
                for model_id,values in sigmas.items():
                    # The only measured input inside predict is the upstream chamber and fixed blank.
                    p=niobium.predict((eb,b1,b2),x,i1[mask],values[idx])
                    trace[model_id]=p.tolist()
                    rec[model_id]=foil.errors(p,i2[mask])
                    if group=='near_edge':
                        d=p/i2[mask]-1.
                        gap=(x>=levels['delta_scf_eV']) & (x<18985.6)
                        rec[model_id].update(posthoc_gap_points=int(gap.sum()),
                                             posthoc_gap_signed=float(d[gap].mean()),
                                             posthoc_gap_mare_contribution=float(abs(d[gap]).sum()/len(d)),
                                             below_signed=float(d[x<18975.6].mean()),
                                             above_signed=float(d[x>=18995.6].mean()))
        if points:
            points.write_text(json.dumps(traces,allow_nan=False)+'\n')
        return dict(**result,blank_sha256=meta['sha256_data'],verified_blank=False,
                    source_sha256={str(k):h['sha256_data'] for k,(h,_) in data.items()},
                    rows=rows,admission=None)


def verify_raw(report,baseline):
    if (report['admission'] is not None or report['verified_blank'] or
            report['blank_sha256']!=baseline['blank_sha256'] or
            report['rows'].keys()!=baseline['rows'].keys()):
        raise ValueError('changed experimental controls')
    for key,record in baseline['rows'].items():
        if report['source_sha256'][key]!=record['input_sha256']:
            raise ValueError('unexpected data')
        for group in ('near_edge','anchor_window'):
            rows=report['rows'][key][group]
            if set(rows)!= {'frozen','ionized_k','ionized_all'}:
                raise ValueError('missing comparisons')
            if rows['ionized_all']['predicted_I2_mean']>rows['ionized_k']['predicted_I2_mean']:
                raise ValueError('negative outer-shell absorption')
            for stats in rows.values():
                if not all(np.isfinite(v) for v in stats.values()):
                    raise ValueError('nonfinite report')
                if (stats['predicted_I2_mean']<=0 or stats['observed_I2_mean']<=0 or
                        abs(stats['predicted_I2_mean']-stats['observed_I2_mean'])>
                        stats['mean_absolute_error_counts']+1.e-7 or
                        stats['rows']!=record[group]['rows'] or
                        stats['observed_I2_mean']!=record[group]['observed_I2_mean'] or
                        not 0<=abs(stats['signed_mean_relative_error'])<=stats['mean_absolute_relative_error']+1.e-12):
                    raise ValueError('changed sample points or impossible mean error')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--atlas-root',type=Path)
    p.add_argument('--local-points',type=Path)
    args=p.parse_args()
    results=Path(__file__).resolve().parents[1]/'results'
    levels=json.loads((results/'rel_atom.json').read_text())['cases']['Nb']['extrapolated']
    out=run(levels,args.atlas_root,args.local_points)
    if args.atlas_root:
        verify_raw(out,json.loads((results/'niobium.json').read_text()))
    print(json.dumps(out,indent=2,allow_nan=False))
