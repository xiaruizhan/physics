"""Do elastic neighbors, natural lifetime or the measurement narrow the discrepancy?

Development scans only. No search over model variants, empirical shift,
sample-specific scale, empirical fit to a measured width or peak matching.
"""
import argparse
import json
from pathlib import Path
import numpy as np
from src import atomic_foil, beam_response, foil_cluster as fc, spinor
from . import beam_check, niobium, paths_check as paths, pf_main, zirconium as zr

SCOPE = dict(version='crystal/1',retrospective=True,fit_to_experiment=False,
             energy_shift_eV=0.,independent_validation=False,eligible_for_material_ranking=False,
             verified_structure=False,measured_bandwidth=False,admission=None)
ELEMENTS = {'Nb':41,'Zr':40}
SCANS = [3639,3921,3918,3922,3919,3951]
STRESS = dict(third_shell={'shells':3}, l4={'lmax':4}, smaller={'fraction':.95})
VARIANTS = ['atom','lifetime','sphere','cluster','cluster_beam',*STRESS,'fine','tail','extend']
DIAGNOSTICS = ['third_shell','l4','smaller','fine','tail','extend']
TOL = dict(refinement_peak=.001,topology_peak=.01)


def _require(ok,reason):
    if not ok:
        raise ValueError(reason)


def scores(x,pred,y,edge,onset):
    _require(x.ndim==1 and x.size and x.shape==pred.shape==y.shape
             and np.isfinite([x,pred,y]).all() and np.all(y>0.) and np.all(pred>0.)
             and onset<edge,'bad measurement comparison')
    low = (x>=edge-45)&(x<edge-25)
    high = (x>=edge+20)&(x<edge+40)
    parts = dict(whole=np.ones(len(x),bool),below=x<onset,gap=(x>=onset)&(x<edge),above=x>=edge)
    _require(low.any() and high.any() and all(m.any() for m in parts.values()),'empty score window')
    ratio = pred/y
    row = {key:pf_main.metrics(ratio[m]-1.) for key,m in parts.items()}
    row['log_step'] = float(np.log(ratio[high]).mean()-np.log(ratio[low]).mean())
    return row


def _energies(rows,el):
    cases = [rows[i]['near_edge'][0] for i in SCANS if (i==3951)==(el=='Zr')]
    grid = {'near':np.unique(np.concatenate(cases))}
    if el=='Zr':
        grid['transfer'] = np.unique(rows[3639]['near_edge'][0])
    return grid


def _bare(lib,a,e0,grid):
    """Separate the K strength from the identical non-K background."""
    out = {}
    def background(nodes):
        v = spinor.outer_shells(lib,a,nodes)
        _require(set(v)==set(a.occupations)-{fc.K},'missing outer shells')
        return sum(v.values())
    for name,x in grid.items():
        lo,hi = (pf_main.RANGE if name=='transfer' or a.Z==41 else zr.WINDOWS['near_edge'])
        e = np.unique(np.r_[x,np.linspace(lo-15.,hi+15.,1801)])
        outer,err = atomic_foil._interpolate(background,(lo-15.,hi+15.),e)
        slots = np.searchsorted(e,x)
        _require(np.array_equal(e[slots],x),'missing original data points')
        zero = spinor.partial(lib,a,fc.K,x,e0)
        out[name] = dict(e=e,slots=slots,err=err,background=outer,atom=outer[slots]+zero)
    return out


def _bands(lib,a,e0,context):
    """Compute one extended support for the K-shell spectral measure."""
    edges = fc.cells(tail=60000.)
    mid = (edges[:-1]+edges[1:])/2
    iso = fc.isolated(lib,a,e0,mid)
    n = int(np.searchsorted(edges,20000.))
    j = int(np.searchsorted(edges,160.))
    m = int(np.searchsorted(edges,240.))
    sphere,local,info = fc.cluster(lib,a,mid[:m])
    measures = {'lifetime':iso[:n], 'sphere':np.r_[sphere[:j],iso[j:n]],
                'cluster':np.r_[local[:j],iso[j:n]], 'extend':np.r_[local,iso[m:n]],
                'tail':np.r_[local[:j],iso[j:]]}
    diagnostics = {}
    for key,mode in STRESS.items():
        _,trial,diagnostics[key] = fc.cluster(lib,a,mid[:j],**mode)
        measures[key] = np.r_[trial,iso[j:n]]
    fine = fc.cells(step=.125)
    half = .5*(fine[:-1]+fine[1:])
    _,refined,_ = fc.cluster(lib,a,half[half<160.])
    fine_edges = np.r_[fine[fine<160.],edges[j:n+1]]
    measures['fine'] = np.r_[refined,iso[j:n]]
    curves = {}
    for name,b in context.items():
        slots,e = b['slots'],b['e']
        x = e[slots]
        variants = {'atom':b['atom']}
        for key,measure in measures.items():
            u = e if key=='cluster' else x
            bound = fine_edges if key=='fine' else edges[:len(measure)+1]
            k = fc.broaden(u-e0,bound,measure,fc.FWHM[a.Z])
            sigma = fc.cross_section(u,k)
            if key=='cluster':
                variants[key] = b['background'][slots]+sigma[slots]
                variants['cluster_beam'] = b['background']+sigma
            else:
                variants[key] = b['background'][slots]+sigma
        curves[name] = (x,e,variants)
    return curves,dict(primary=info,sensitivity=diagnostics,
                       K_FWHM_eV=fc.FWHM[a.Z],threshold_eV=e0,
                       non_K_max_rel=max(b['err'] for b in context.values()))


def _element(lib,rows,el):
    a,e0,_ = atomic_foil.threshold_scf(ELEMENTS[el])
    return _bands(lib,a,e0,_bare(lib,a,e0,_energies(rows,el)))


def _transmission(curves,scan,el,key,x):
    native,grid,variants = curves[el]['transfer' if scan==3639 and el=='Zr' else 'near']
    v = variants[key]
    if scan==3639:
        trans = np.exp(-pf_main.depth(el,v))
    else:
        trans = (niobium.nb_transmission if el=='Nb' else zr.transmission)(v)
    if key=='cluster_beam':
        station = 'BL9C' if scan==3639 else 'BL5S1'
        return beam_response.gaussian(grid,trans,x,x*beam_check.WIDTHS[station])[0]
    idx = np.searchsorted(native,x)
    _require(np.array_equal(native[idx],x),'unavailable native energy')
    return trans[idx]


def _case(curves,rows,scan,physics):
    el = 'Zr' if scan==3951 else 'Nb'
    x,b,y = rows[scan]['near_edge']
    onset = physics[el]['threshold_eV']
    edge = paths.EDGE[el]
    predictions,models = {},{}
    for model in VARIANTS:
        transmission = _transmission(curves,scan,el,model,x)
        if scan==3639:
            transmission /= _transmission(curves,scan,'Zr',model,x)
        pred = predictions[model] = b*transmission
        models[model] = scores(x,pred,y,edge,onset)
    primary = predictions['cluster']
    peak = {key:float(np.max(abs(predictions[key]/primary-1))) for key in DIAGNOSTICS}
    summary = dict(element=el,models=models,max_relative_change=peak,
                   refinement_resolved=all(peak[k]<=TOL['refinement_peak'] for k in ['fine','tail','extend']),
                   structure_stable=all(peak[k]<=TOL['topology_peak'] for k in STRESS))
    private = dict(energy_eV=x.tolist(),observed=y.tolist(),
                   predictions={k:v.tolist() for k,v in predictions.items()})
    return summary,private


def run(root,points=None):
    rows,sources = beam_check._inputs(Path(root))
    physics,curves,runs,private = {},{},{},{}
    with spinor.build_kernel() as lib:
        for el in ELEMENTS:
            curves[el],physics[el] = _element(lib,rows,el)
    for scan in SCANS:
        runs[str(scan)],private[str(scan)] = _case(curves,rows,scan,physics)
    report = dict(SCOPE,limits=TOL,input_sha256={k:o['sha256'] for k,o in sources.items()},
                  physics=physics,runs=runs)
    verify(report)
    if points is not None:
        f = Path(points).resolve()
        _require(not f.is_relative_to(paths.ROOT.parent),'private views stay outside repository')
        with f.open('x') as stream:
            json.dump(private,stream,allow_nan=False)
    return report


def verify(report):
    _require(set(report)==set(SCOPE)|{'limits','input_sha256','physics','runs'}
             and all(type(report[k]) is type(v) and report[k]==v for k,v in SCOPE.items())
             and report['limits']==TOL,'scope or tolerances changed')
    old = paths._saved('beam_check')
    _require(report['input_sha256']=={k:r['sha256'] for k,r in old['sources'].items()}
             and set(report['physics'])==set(ELEMENTS)
             and set(report['runs'])==set(map(str,SCANS)),'missing evidence')
    for el,z in ELEMENTS.items():
        p = report['physics'][el]
        main = p['primary']
        _require(p['K_FWHM_eV']==fc.FWHM[z] and abs(p['threshold_eV']-old['atom'][el]['threshold_eV'])<1.e-5
                 and 0<=p['non_K_max_rel']<1.e-4 and main['sites']==(15 if z==41 else 13)
                 and main['lmax']==3 and set(p['sensitivity'])==set(STRESS)
                 and p['sensitivity']['third_shell']['sites']>main['sites']
                 and p['sensitivity']['l4']['lmax']==4
                 and abs(p['sensitivity']['smaller']['sphere_radius_bohr']/main['sphere_radius_bohr']-.95)<1.e-10,
                 'changed physical inputs')
        for item in [main,*p['sensitivity'].values()]:
            _require(0<=item['partial_wave_unitarity_error']<1.e-10
                     and 0<item['reduced_unknowns']<item['full_unknowns'],'invalid numerical check')
    for key,run in report['runs'].items():
        v,peak = run['models'],run['max_relative_change']
        base = old['targets'][key]['near_edge']
        _require(set(v)==set(VARIANTS) and len(peak)==len(DIAGNOSTICS) and set(peak)==set(DIAGNOSTICS)
                 and all(np.isfinite(q) and q>=0. for q in peak.values())
                 and run['element']==('Zr' if key=='3951' else 'Nb')
                 and run['refinement_resolved'] is all(peak[k]<=TOL['refinement_peak']
                                                        for k in ['fine','tail','extend'])
                 and run['structure_stable'] is all(peak[k]<=TOL['topology_peak'] for k in STRESS),
                 'incomplete models or incorrect convergence flags')
        for metric in v.values():
            allpts = metric['whole']
            _require(set(metric)=={'whole','log_step',*paths.BANDS} and np.isfinite(metric['log_step'])
                     and metric['gap']['rows']==base['gap']['rows'] and allpts['rows']==base['rows']
                     and sum(metric[g]['rows'] for g in paths.BANDS)==allpts['rows'],'lost native rows')
            for band in ('whole',*paths.BANDS):
                b = metric[band]
                _require(type(b['rows']) is int and b['rows']>0 and np.isfinite(list(b.values())).all()
                         and b['mare']>=abs(b['bias'])-1.e-12 and b['mean_abs_log_error']>=0.,'invalid score')
            for f in ('mare','bias','mean_abs_log_error'):
                avg = sum(metric[g]['rows']*metric[g][f] for g in paths.BANDS)/allpts['rows']
                _require(abs(allpts[f]-avg)<1.e-11,'nonadditive scores')
        _require(abs(base['point_mare']-v['atom']['whole']['mare'])<1.e-6
                 and abs(base['gap']['point_mare']-v['atom']['gap']['mare'])<1.e-6,'changed reference')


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
