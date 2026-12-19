"""Predeclared boundary and state-occupancy counterfactuals, no target alignment."""
import argparse
import json
from pathlib import Path
import numpy as np

from src import metal, scattering, foil_cluster as fc, spinor, atomic_foil
from . import beam_check, paths_check as paths, crystal_check as cc, pf_main, niobium, zirconium as zr

SCOPE = dict(cc.SCOPE,version='metal/1',crystal_scf=False,transfer='isolated_lifetime')
VARIANTS = ('continuous','overlap','metal','metal_beam','third_shell','l4','smaller','fine','single')
CHECKS = ('third_shell','l4','smaller','fine')
_require = cc._require


def strength(lib,a,x,env,*,occupied=True,shells=2,lmax=3):
    """x counts unoccupied energies above the model onset. No change of photon axis."""
    kinetic = np.asarray(x)+env.mu*fc.HARTREE_EV if occupied else np.asarray(x)
    k,t,d = fc.match(lib,a,kinetic,env.radius,lmax,field=env.field)
    if not shells:
        return fc.single(d)
    return scattering.Cluster(*scattering.geometry(a.Z,shells),lmax).strength(k,t,d)


def _models(lib,a,e0,context):
    env = metal.cell(a)
    reference = metal.cell(a,overlap=False)
    reduced = metal.cell(a,fraction=.95)
    check = metal.cell(a,cutoff=6)
    edges = fc.cells()
    mid = (edges[1:]+edges[:-1])/2
    j = int(np.searchsorted(edges,160.))
    fine = np.linspace(0.,160.,1281)
    e = mid[:j]
    tail = fc.isolated(lib,a,e0,mid[j:])
    info = dict(threshold_eV=e0,K_FWHM_eV=fc.FWHM[a.Z],mu_eV=env.mu*fc.HARTREE_EV,
                interstitial_level_eV=env.interstitial*fc.HARTREE_EV,
                previous_jump_eV=float(-np.interp(env.radius,a.r,a.v)*fc.HARTREE_EV),
                sphere_electrons=env.inner,interstitial_electrons=env.density*env.volume,
                density_per_bohr3=env.density,interstitial_bohr3=env.volume,sphere_bohr=env.radius,
                cutoff_eV_change=float(max(abs(env.mu-check.mu),abs(env.interstitial-check.interstitial))
                                       *fc.HARTREE_EV))
    if 'transfer' in context:
        iso = np.r_[fc.isolated(lib,a,e0,e),tail]
        b = context['transfer']
        slots = b['slots']
        u = b['e'][slots]
        for_beam = b['background']+fc.cross_section(b['e'],fc.broaden(b['e']-e0,edges,iso,fc.FWHM[a.Z]))
        v = {k:for_beam[slots] for k in VARIANTS}
        v['metal_beam'] = for_beam
        transfer = (u,b['e'],v)
    else:
        transfer = None
    M = dict(continuous=strength(lib,a,e,reference,occupied=False),
             overlap=strength(lib,a,e,env,occupied=False),
             metal=strength(lib,a,e,env),
             single=strength(lib,a,e,env,shells=0),
             third_shell=strength(lib,a,e,env,shells=3),
             l4=strength(lib,a,e,env,lmax=4),
             smaller=strength(lib,a,e,reduced),
             fine=strength(lib,a,.5*(fine[:-1]+fine[1:]),env))
    b = context['near']
    slots = b['slots']
    native = b['e'][slots]
    variants = {}
    for key,y in M.items():
        x = b['e'] if key=='metal' else native
        bound = np.r_[fine[:-1],edges[j:]] if key=='fine' else edges
        f = fc.cross_section(x,fc.broaden(x-e0,bound,np.r_[y,tail],fc.FWHM[a.Z]))
        if key=='metal':
            variants['metal_beam'] = b['background']+f
            variants[key] = variants['metal_beam'][slots]
        else:
            variants[key] = b['background'][slots]+f
    return dict(near=(native,b['e'],variants),transfer=transfer),info


def _case(curves,rows,scan,physics):
    x,b,y = rows[scan]['near_edge']
    el = 'Zr' if scan==3951 else 'Nb'
    preds,models = {},{}
    for key in VARIANTS:
        def get(element):
            name = 'transfer' if element=='Zr' and scan==3639 else 'near'
            u,grid,sigmas = curves[element][name]
            sigma = sigmas[key]
            if scan==3639:
                T = np.exp(-pf_main.depth(element,sigma))
            else:
                T = (niobium.nb_transmission if element=='Nb' else zr.transmission)(sigma)
            if key=='metal_beam':
                width = x*beam_check.WIDTHS['BL9C' if scan==3639 else 'BL5S1']
                return cc.beam_response.gaussian(grid,T,x,width)[0]
            idx = np.searchsorted(u,x)
            _require(np.array_equal(u[idx],x),'missing rows')
            return T[idx]
        pred = preds[key] = b*get(el)/(get('Zr') if scan==3639 else 1.)
        models[key] = cc.scores(x,pred,y,paths.EDGE[el],physics[el]['threshold_eV'])
    peak = {key:float(np.max(abs(preds[key]/preds['metal']-1.))) for key in CHECKS}
    public = dict(element=el,models=models,max_relative_change=peak,
                  refinement_resolved=peak['fine']<=cc.TOL['refinement_peak'],
                  structure_stable=all(peak[k]<=cc.TOL['topology_peak'] for k in cc.STRESS))
    return public,dict(energy_eV=x.tolist(),observed=y.tolist(),
                       predictions={k:v.tolist() for k,v in preds.items()})


def run(root,points=None):
    rows,sources = beam_check._inputs(Path(root))
    curves,physics,runs,private = {},{},{},{}
    with spinor.build_kernel() as lib:
        for el,z in cc.ELEMENTS.items():
            a,e0,_ = atomic_foil.threshold_scf(z)
            context = cc._bare(lib,a,e0,cc._energies(rows,el))
            curves[el],physics[el] = _models(lib,a,e0,context)
    for scan in cc.SCANS:
        runs[str(scan)],private[str(scan)] = _case(curves,rows,scan,physics)
    report = dict(SCOPE,input_sha256={k:v['sha256'] for k,v in sources.items()},
                  physics=physics,limits=cc.TOL,runs=runs)
    verify(report)
    if points is not None:
        f = Path(points).resolve()
        _require(not f.is_relative_to(paths.ROOT.parent),'private views outside repository')
        with f.open('x') as fp:
            json.dump(private,fp,allow_nan=False)
    return report


def verify(report):
    ref = paths._saved('crystal')
    _require(set(report)==set(SCOPE)|{'limits','input_sha256','physics','runs'}
             and all(type(report[k]) is type(v) and report[k]==v for k,v in SCOPE.items())
             and report['limits']==cc.TOL and report['input_sha256']==ref['input_sha256']
             and set(report['physics'])==set(cc.ELEMENTS)
             and set(report['runs'])==set(ref['runs']),'different inputs')
    for el,z in cc.ELEMENTS.items():
        p = report['physics'][el]
        gas = p['interstitial_electrons']
        k = (3*np.pi**2*p['density_per_bohr3'])**(1/3)
        mu = k*k/(np.hypot(1.,k/metal.rel_atom.NIST_C)+1.)*fc.HARTREE_EV
        _require(abs(p['threshold_eV']-ref['physics'][el]['threshold_eV'])<1.e-5
                 and p['K_FWHM_eV']==fc.FWHM[z] and 0.<gas<6.
                 and abs(z-gas-p['sphere_electrons'])<1.e-8
                 and abs(gas-p['density_per_bohr3']*p['interstitial_bohr3'])<1.e-8
                 and abs(mu-p['mu_eV'])<1.e-7 and p['interstitial_level_eV']<0.
                 and 0.<=p['cutoff_eV_change']<1.e-4,'invalid charge or reference')
    for key,run in report['runs'].items():
        original = ref['runs'][key]
        peak = run['max_relative_change']
        _require(run['element']==original['element'] and set(run['models'])==set(VARIANTS)
                 and set(peak)==set(CHECKS) and all(np.isfinite(x) and x>=0. for x in peak.values())
                 and run['refinement_resolved'] is (peak['fine']<=cc.TOL['refinement_peak'])
                 and run['structure_stable'] is all(peak[k]<=cc.TOL['topology_peak'] for k in cc.STRESS),
                 'missing controls or wrong conclusions')
        for row in run['models'].values():
            for band in ('whole',*paths.BANDS):
                b = row[band]
                _require(b['rows']==original['models']['atom'][band]['rows']
                         and np.isfinite(list(b.values())).all() and abs(b['bias'])<=b['mare']+1.e-12
                         and b['mean_abs_log_error']>=0. and np.isfinite(row['log_step']),'bad signal')
            for f in ('mare','bias','mean_abs_log_error'):
                avg = sum(row[g]['rows']*row[g][f] for g in paths.BANDS)/row['whole']['rows']
                _require(abs(row['whole'][f]-avg)<1.e-11,'nonadditive scores')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--atlas-root',required=True,type=Path)
    parser.add_argument('--local-points',type=Path)
    parser.add_argument('--output',type=Path)
    args = parser.parse_args()
    text = json.dumps(run(args.atlas_root,args.local_points),indent=2,allow_nan=False)+'\n'
    if args.output:
        with args.output.open('x') as stream:
            stream.write(text)
    else:
        print(text,end='')
