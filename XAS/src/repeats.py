"""Repeatability diagnostic for co-located LUCIA fluorescence acquisitions."""
from dataclasses import dataclass
from hashlib import sha256
from io import StringIO
import re

import numpy as np


@dataclass(frozen=True)
class Scan:
    location: str
    element: str
    edge: str
    number: int
    total: int
    start: int
    stop: int
    configuration: tuple
    recipe: tuple
    table: np.ndarray
    correction_error: float


def require(ok, message):
    if not ok:
        raise ValueError(message)


def seconds(text):
    h,m,s = map(int,text.split(':'))
    require(0<=h<24 and 0<=m<60 and 0<=s<60,'clock')
    return 3600*h+60*m+s


def parse(text, element, edge):
    def get(key):
        hits = re.findall(r'(?mi)^#[ \t]*'+key+r'[ \t]*:[ \t]*([^\r\n]+)',text)
        require(len(hits)==1, 'missing or repeated '+key)
        return hits[0].strip()

    require('XAS / LUCIA / SOLEIL' in text[:120],'beamline')
    fields = [get(k) for k in ('TARGET','Date','Horizontal','Vertical','Depth','Rotation')]
    require(all(fields) and np.isfinite(list(map(float,fields[2:]))).all(),'position')
    location = sha256('|'.join(fields).encode()).hexdigest()
    number, total = int(get(r'Scan N.?')), int(get(r'Total number of scan\(s\)'))
    start,stop = seconds(get('Start of this scan')),seconds(get('End of this scan'))
    config = tuple(get(k) for k in ('ROI_inf','ROI_sup','Monochromator Crystal',
                                    'Undulator Polarization','Undulator Harmonic'))
    filt = get('Low pass filter angle[^:\n]*')
    settings = tuple(map(float,re.findall(r'[-+]?\d+(?:\.\d+)?',filt)))
    require(len(settings)==2,'low pass filter')
    plan = tuple(tuple(map(float,l[2:].split())) for l in text.splitlines() if l.startswith('##'))
    require(plan and all(len(r)==5 and np.isfinite(r).all() and r[0]==i and
                         r[1]<r[2] and min(r[3:])>0 for i,r in enumerate(plan,1)),'recipe')
    labels = re.findall(r'(?m)^#\s*(Energy\s+Io[^\r\n]+)',text)
    require(len(labels)==1 and labels[0].split()==
            'Energy Io FY DeadTime FY_c TEY It Ctr4'.split(),'column order')
    a = np.loadtxt(StringIO(text),ndmin=2)
    require(a.shape[1]==8 and len(a)>=3 and np.isfinite(a).all(),'table')
    x, io, fy, dead, corrected = a.T[:5]
    require(np.all(np.diff(x)>0) and np.all(io>0) and np.all(fy>=0) and
            np.all(fy==np.rint(fy)) and np.all((dead>=0)&(dead<100)),'readings')
    error = float(np.max(abs(corrected-fy/(1-dead/100))/np.maximum(1.,abs(corrected))))
    require(error<=1e-5,'dead-time column')
    return Scan(location,element,edge,number,total,start,stop,config+settings,plan,a,error)


def in_scan_band(element,edge,x):
    # Broad non-overlapping scan bands. These are protocol guards, not edge fits.
    limits = {('Fe','K'):(6800,7600), ('S','K'):(2300,2650),
              ('Nb','L2/L3'):(2200,2700)}
    band = limits.get((element,edge))
    return bool(band and band[0]<=x.min() and x.max()<=band[1])


def qualify(scans):
    """Fail the entire candidate group when the sequence is ambiguous."""
    require(len(scans)>=2,'need at least two files')
    scans = sorted(scans,key=lambda r:r.number)
    first = scans[0]
    problems = []
    if not all(in_scan_band(s.element,s.edge,s.table[:,0]) for s in scans):
        problems.append('edge')
    if any((s.location,s.element,s.edge)!=(first.location,first.element,first.edge) for s in scans):
        problems.append('identity')
    if len({s.table[:,[0,1,2]].tobytes() for s in scans})!=len(scans):
        problems.append('duplicate')
    if any(s.total!=len(scans) or s.number!=i for i,s in enumerate(scans,1)):
        problems.append('series')
    if any(s.start>=s.stop for s in scans) or any(
            a.stop>b.start for a,b in zip(scans,scans[1:])):
        problems.append('time')
    if any(s.configuration!=first.configuration for s in scans):
        problems.append('configuration')
    if any(s.recipe!=first.recipe or any(r[4]!=1 for r in s.recipe) for s in scans):
        problems.append('recipe')
    half_step = .5*min(r[3] for r in first.recipe)
    if any(s.table.shape!=first.table.shape or
           np.max(abs(s.table[:,0]-first.table[:,0]))>half_step for s in scans):
        problems.append('readback')
    return problems


def count_budget(f1,f2,e1,e2):
    """Conditional Poisson diagnostic with exposures treated as fixed inputs."""
    require(all(a.shape==f1.shape and np.isfinite(a).all() for a in (f1,f2,e1,e2))
            and np.all(e1>0) and np.all(e2>0) and np.all(f1>=0) and np.all(f2>=0),'exposure')
    total = f1+f2
    keep = total>0
    require(keep.any(),'empty signal')
    # Var(F2/e2 - F1/e1 | total) = total/(e1*e2)
    delta = f2/e2 - f1/e1
    var = total/(e1*e2)
    return dict(pearson_mean=float(np.mean(delta[keep]**2/var[keep])),
                expected_mse=float(np.mean(var)), observed_mse=float(np.mean(delta**2)))


def relative_rms(a,b):
    scale = np.mean((a+b)/2)
    require(scale>0,'empty mean')
    return float(np.sqrt(np.mean((b-a)**2))/scale)


def compare(a,b):
    """Use paired acquisition steps with no fitting, regridding or area rescaling."""
    x1,i1,f1,d1 = a.table.T[:4]
    x2,i2,f2,d2 = b.table.T[:4]
    e1,e2 = i1*(1-d1/100),i2*(1-d2/100)
    y1,y2 = f1/e1,f2/e2
    budget = count_budget(f1,f2,e1,e2)
    scale = np.mean((y1+y2)/2)
    return dict(points=len(x1),elapsed_s=b.start-a.start,
                energy_readback_eV=float(np.max(abs(x1-x2))),
                peak_deadtime_pct=float(max(d1.max(),d2.max())),
                io_rms=relative_rms(i1,i2), fy_rms=relative_rms(f1,f2),
                ratio_rms=relative_rms(f1/i1,f2/i2),response_rms=relative_rms(y1,y2),
                net_change=float(np.mean(y2-y1)/scale),
                count_rms=float(np.sqrt(budget['expected_mse'])/scale),
                excess_rel_mse=float((budget['observed_mse']-budget['expected_mse'])/scale**2),
                pearson_mean=budget['pearson_mean'])


def shared_floor(a,b):
    """Minimum relative RMSE of a shared response at exactly equal energies."""
    if not np.array_equal(a.table[:,0],b.table[:,0]):
        return None
    return compare(a,b)['response_rms']/2


def contrast(s,anchors):
    """Exploratory two-energy contrast, never a valence fit or energy correction."""
    x,io,fy,dead = s.table.T[:4]
    if not x[0]<=anchors[0]<anchors[1]<=x[-1]:
        return None
    low,high = np.interp(anchors,x,fy/(io*(1-dead/100)))
    return float((high-low)/(high+low)) if low+high>0 else None


def describe(pairs):
    if not pairs:
        return dict(groups=0)
    metrics = {key:dict(zip(('q10','median','q90'),
                   np.quantile([p[key] for p in pairs],[.1,.5,.9]).tolist(),strict=True))
               for key in pairs[0]}
    return dict(groups=len(pairs),point_pairs=sum(p['points'] for p in pairs),
                positive_change=sum(p['net_change']>0 for p in pairs),
                above_count_mse=sum(p['excess_rel_mse']>0 for p in pairs),
                **metrics)


def verify(r):
    require(r['version']=='XAS-LUCIA/1','version')
    n = r['accepted_groups']
    require(n>0 and n+r['excluded_groups']==r['candidate_groups']
            and r['candidate_files']==r['accepted_files']+r['excluded_files']
            and 2*n<=r['accepted_files'] and r['candidate_files']<=r['source_files']
            and r['candidate_edge_conflicts']<=r['all_edge_conflicts'],'cohort')
    require(sum(r['excluded_primary'].values())==r['excluded_groups']
            and all(r['exclusion_flags'][k]>=v for k,v in r['excluded_primary'].items()),'rejections')
    for tab in ('by_element','by_window','by_deadtime'):
        require(sum(v['groups'] for v in r[tab].values())==n and
                sum(v.get('point_pairs',0) for v in r[tab].values())==r['first_pair']['point_pairs'],tab)
    require(r['first_pair']['groups']==n and r['extended']['groups']<=n
            and 0<=r['deadtime_formula_max_error']<=1e-5,'summary')
    floor = r['shared_response_bound']
    require(0<floor['groups']<=n and 0<=floor['q10']<=floor['median']<=floor['q90'],
            'shared response bound')
    n_ext = r['extended']['groups']
    require(r['extended_first_pair']['groups']==n_ext and
            0<=r['extended_larger_rms']<=n_ext, 'matched repeats')
    for element,v in r['contrast'].items():
        require(0<=v['long_positive']<=v['long_groups']<=v['groups']<=r['by_element'][element]['groups']
                and 0<=v['positive']<=v['groups'] and abs(v['median_change'])<=2,
                'anchor comparison')
    for group in [r['first_pair'],r['extended'],r['extended_first_pair'],*r['by_element'].values(),
                  *r['by_window'].values(),*r['by_deadtime'].values()]:
        if not group['groups']:
            continue
        require(0<=group['positive_change']<=group['groups']
                and 0<=group['above_count_mse']<=group['groups'],'signs')
        for k in ('io_rms','fy_rms','ratio_rms','response_rms','energy_readback_eV','elapsed_s',
                  'count_rms','net_change','excess_rel_mse','pearson_mean','peak_deadtime_pct','points'):
            stats = group[k]
            require(np.isfinite(list(stats.values())).all() and
                    stats['q10']<=stats['median']<=stats['q90'] and
                    (stats['q10']>=0 or k in ('net_change','excess_rel_mse')), k)
