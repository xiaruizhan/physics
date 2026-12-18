"""Independent, offline check of workbench projects. Never emits free text or raw data."""
from bisect import bisect_right
from math import isfinite,fsum,sqrt
from ofp import require,digest

def finite(x):
    return type(x) in (float,int) and isfinite(x)

def normalize(rows,edge,pre=False):
    require(isinstance(rows,list) and len(rows)>=8 and all(isinstance(r,list) and len(r)==2
            and all(map(finite,r)) for r in rows),'invalid data column')
    xs,ys=zip(*rows)
    require(all(a<b for a,b in zip(xs,xs[1:])),'energy order')
    def sample(e):
        x=e+edge
        require(xs[0]-1e-7<=x<=xs[-1]+1e-7,'missing coverage')
        i=min(max(1,bisect_right(xs,x)),len(xs)-1)
        return ys[i-1]+(x-xs[i-1])*(ys[i]-ys[i-1])/(xs[i]-xs[i-1])
    a=b=0.
    if pre:
        x=list(range(-75,-24))
        y=list(map(sample,x))
        b=fsum(y)/len(y)
        a=fsum((t+50)*s for t,s in zip(x,y))/fsum((t+50)**2 for t in x)
    v=[sample(10+i/4)-b-a*(60+i/4) for i in range(121)]
    factor=(fsum(v[1:-1])+.5*(v[0]+v[-1]))/120.
    require(isfinite(factor) and factor>1.e-13,'normalization failed')
    return [t/factor for t in v]

def inspect(p,data):
    require(p.get('format')=='ofp-xas-project-1','unknown project type')
    edge=p.get('edge')
    require(finite(edge) and edge>0 and isinstance(p.get('baseline'),bool),'edge and baseline')
    model=next((v for v in data['models'] if v['id']==p['model']),None)
    m=p['material']
    ref=data['reference']['systems'].get(m)
    require(model and (m=='custom' or (ref and ref['edge']==edge)),'material mismatch')
    def grid(y):return [[edge+10+i/4,t] for i,t in enumerate(y)]
    exp=p['exp']
    if exp is None:
        require(ref and not p['baseline'],'provide an experimental spectrum')
        scans=[t['mu'] for t in ref['scans'] if p['scan']=='mean' or p['scan']==t['id']]
        require(scans,'unknown scan')
        exp=grid([fsum(values)/len(scans) for values in zip(*scans)])
    theory=p['pred']
    if theory is None:
        require(ref,'provide a predicted spectrum')
        theory=grid(model['systems'][m]['mu'])
    y=normalize(exp,edge,p['baseline'])
    z=normalize(theory,edge)
    err=[a-b for a,b in zip(y,z)]
    center=abs(fsum((10+i/4)*t*(.5 if i in (0,120) else 1.) for i,t in enumerate(err))/120)
    loss=fsum(map(abs,err))/121
    return dict(format='ofp-private-check-1',status='personal',inputHash=digest(dict(x=exp,y=theory,e0=edge,baseline=p['baseline'])),
                source='imported' if p['exp'] is not None or p['pred'] is not None else 'frozen',
                mae=loss,rmse=sqrt(fsum(t*t for t in err)/121),centroid=center,
                constant=fsum(abs(1-t) for t in y)/121,flagged=bool(p.get('flagged')))
