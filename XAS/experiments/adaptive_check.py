"""Offline selection of computed angular prefixes. No speed claim."""
import argparse
import json
from pathlib import Path
import numpy as np
from src import spinor, rel_atom
from . import angular_check as angular, beam_check, resolved_check as rc, paths_check as paths
from .crystal_check import _transmission, ELEMENTS, SCANS, _require
from src.atomic_photo import HARTREE_EV

SCOPE = dict(version='angular-policy/1',replay_only=True,measurement_fit=False,
             speedup=None,admission=None,reference_lmax=rc.TOP,raw_limit=.005,readout_limit=.001)
TRIALS = {'minus':-1,'nominal':0,'plus':1}


def choose(k,r,b):
    k = np.asarray(k,float)
    _require(k.ndim==1 and k.size and np.all(np.isfinite(k)&(k>0.)) and r>0.
             and b in TRIALS.values() and np.max(k*r)<=rc.TOP-b,'unavailable partial wave')
    return np.maximum(3,np.ceil(k*r).astype(int)+b)


def used(x):
    return np.isin(x,angular.OFFSET)


def policy(packet,el):
    x = np.arange(.125,160.,.25)
    old = used(x)
    p = paths._saved('metal')['physics'][el]
    e = (x+p['mu_eV'])/HARTREE_EV
    k = np.sqrt(e*(2+e/rel_atom.NIST_C**2))
    y = np.asarray(packet[el]['values'])
    _require(y.shape==(len(x),len(rc.LEVELS)) and np.isfinite(y).all() and np.all(y>0.),'bad strengths')
    rules,checks = {},{}
    for name,b in TRIALS.items():
        l = rules[name] = choose(k,p['sphere_bohr'],b)
        delta = abs(y[np.arange(len(y)),l-rc.LEVELS[0]]/y[:,-1]-1.)
        def stats(data):
            return dict(points=int(len(data)),maximum=float(max(data)),
                        violations=int((data>SCOPE['raw_limit']).sum()))
        checks[name] = dict(order_counts=np.bincount(l,minlength=rc.TOP+1)[3:].tolist(),
                            sparse=stats(delta[old]),new=stats(delta[~old]))
    rules['fixed'] = np.full(len(x),rc.TOP)
    return rules,checks


def run(root,packet,previous):
    rows,sources = beam_check._inputs(Path(root))
    curves,physics,runs = {},{},{}
    with spinor.build_kernel() as lib:
        for el in ELEMENTS:
            rules,physics[el] = policy(packet,el)
            curves[el],_ = rc._curves(lib,rows,el,packet,choices=rules)
    for i in SCANS:
        el = 'Zr' if i==3951 else 'Nb'
        x,b,y = rows[i]['near_edge']
        predictions = {}
        for key in [*TRIALS,'fixed']:
            f = _transmission(curves,i,el,key,x)
            if i==3639:
                f /= _transmission(curves,i,'Zr',key,x)
            predictions[key] = f*b
        old = previous[str(i)]
        _require(np.array_equal(x,old['energy_eV']) and np.array_equal(y,old['observed'])
                 and np.max(abs(predictions['fixed']/old['predictions']['l12']-1.))<1.e-9,
                 'fixed branch changed')
        runs[str(i)] = {}
        for key in TRIALS:
            delta = abs(predictions[key]/predictions['fixed']-1.)
            runs[str(i)][key] = dict(rows=int(len(x)),maximum=float(delta.max()),
                  violations=int((delta>SCOPE['readout_limit']).sum()),
                  mare=float(abs(predictions[key]/y-1.).mean()))
    d = dict(SCOPE,physics=physics,runs=runs,input_sha256={k:v['sha256'] for k,v in sources.items()})
    verify(d)
    return d


def verify(d):
    original = paths._saved('resolved')
    _require(set(d)==set(SCOPE)|{'input_sha256','physics','runs'}
             and all(type(d[k]) is type(v) and d[k]==v for k,v in SCOPE.items())
             and d['input_sha256']==original['input_sha256'] and set(d['runs'])==set(original['runs'])
             and set(d['physics'])==set(ELEMENTS),'invalid adaptive scope')
    def validate(v,n,limit):
        _require(type(v['violations']) is int and 0<=v['violations']<=n
                 and 0.<=v['maximum']<np.inf and (v['violations']==0)==(v['maximum']<=limit),
                 'wrong angular tolerance')
    for trial in [*d['physics'].values(),*d['runs'].values()]:
        _require(set(trial)==set(TRIALS),'missing policy')
    packet = rc.reference()
    for el,trial in d['physics'].items():
        _,predicted = policy(packet,el)
        for name,obs in trial.items():
            counts = obs['order_counts']
            _require(counts==predicted[name]['order_counts'],'wrong orders for dispersion')
            _require(len(counts)==len(rc.LEVELS) and sum(counts)==640
                     and all(type(c) is int and c>=0 for c in counts),'bad cutoff counts')
            for part,n in [('new',630),('sparse',10)]:
                v = obs[part]
                _require(v['points']==n,'different grids')
                validate(v,n,SCOPE['raw_limit'])
                check = predicted[name][part]
                _require(v['violations']==check['violations'] and abs(v['maximum']-check['maximum'])<1.e-8,
                         'failed theoretical replay')
    for i,trial in d['runs'].items():
        ref = original['runs'][i]['models']['l12']['whole']
        for row in trial.values():
            _require(row['rows']==ref['rows'] and row['mare']>=0. and
                     abs(row['mare']-ref['mare'])<=row['maximum']*(1.+ref['bias'])+1.e-12,
                     'angular choice incompatible with recorded error')
            validate(row,ref['rows'],SCOPE['readout_limit'])


if __name__=='__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ['atlas-root','cache','previous']:
        cli.add_argument('--'+name,required=True,type=Path)
    args = cli.parse_args()
    doc = run(args.atlas_root,json.loads(args.cache.read_bytes()),json.loads(args.previous.read_bytes()))
    print(json.dumps(doc,indent=2,allow_nan=False))
