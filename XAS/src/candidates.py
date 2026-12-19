"""Retrospective screening on native energies. No structure assignments."""
import hashlib
from collections import defaultdict

import numpy as np

WINDOW = (4976.4, 5006.4)


def vectors(x, y):
    x, y = (np.asarray(a, dtype='<f8') for a in (x, y))
    if (x.ndim != 1 or len(x) < 2 or y.shape != x.shape or
            not np.all(np.isfinite([x, y]))):
        raise ValueError('expected two finite, matching 1D arrays')
    return x, y


def fingerprint(x, y):
    x, y = vectors(x, y)
    if np.any(np.diff(x) <= 0):
        raise ValueError('non-increasing energy')
    return hashlib.sha256(x.tobytes() + y.tobytes()).hexdigest()


def archive_identity(doc, key):
    task, element, edge = key
    def name(value):
        return value.get('element') if isinstance(value,dict) else value
    if (doc['task_id'] != task or doc['spectrum_id'] != f'{task}-XANES-{element}-{edge}' or
            any((d['spectrum_type'], name(d['absorbing_element']), d['edge']) != ('XANES', element, edge)
                for d in (doc, doc['spectrum']))):
        raise ValueError('archive identity mismatch')


def linked_record(rec, docs):
    identities, curves = set(), defaultdict(set)
    for link, d in docs:
        if (link != 'candidate:' + d['spectrum_id'] or d['material_id'] not in rec['candidates']
                or (d['absorbing_element'], d['edge']) != (rec['absorber'], rec['edge'])):
            raise ValueError('unexpected simulation link')
        identities.add(d['spectrum_id'])
        curves[(d['spectrum_type'], fingerprint(d['energy'],d['intensity']))].add(d['material_id'])
    return dict(distinct=len(curves), sources=len(identities),
                collisions=sorted(sorted(ids) for ids in curves.values() if len(ids)>1))


def signal(mode, incident, response):
    i, r = vectors(incident, response)
    if np.any(i<=0) or np.any(r<=0):
        raise ValueError('invalid current')
    if mode == 'transmission':
        return np.log(i) - np.log(r)
    if mode == 'fluorescence':
        return r / i
    raise ValueError('unsupported measurement')


def direction(x, y, slope=True):
    z = y - y.mean()
    if slope:
        u = x - x.mean()
        z -= u * ((u @ z) / (u @ u))
    n = np.linalg.norm(z)
    if not np.isfinite(n) or n <= np.linalg.norm(y)*1e-12:
        raise ValueError('no resolved shape')
    return z/n


def leaders(scores):
    best = max(scores.values())
    return sorted(k for k,v in scores.items() if best-v<=1e-12)


def compare(energy, obs, bank):
    x, y = vectors(energy, obs)
    fingerprint(x, y)
    lo, hi = WINDOW
    sel = (x>=lo) & (x<=hi)
    x, y = x[sel], y[sel]
    block = np.searchsorted(np.linspace(lo,hi,7)[1:-1], x, side='right')
    if len(bank)<2 or min(np.bincount(block, minlength=6))<2:
        raise ValueError('insufficient candidates or missing energy blocks')
    projected = {}
    for key, (a,b) in sorted(bank.items()):
        fingerprint(a,b)
        if a[0]>x[0] or a[-1]<x[-1]:
            raise ValueError('extrapolation prohibited')
        projected[key]=np.interp(x,a,b)

    def evaluate(keep, slope=True):
        ref = direction(x[keep],y[keep],slope)
        return {k:float(np.clip(ref @ direction(x[keep],v[keep],slope),-1,1))
                for k,v in projected.items()}

    scores = evaluate(slice(None))
    sensitivity = evaluate(slice(None),False)
    sorted_scores = sorted(scores.values(),reverse=True)
    return dict(points=len(x), range_eV=[float(x[0]), float(x[-1])],
                cosine=scores, first=leaders(scores), margin=sorted_scores[0]-sorted_scores[1],
                center_only=sensitivity, center_first=leaders(sensitivity),
                omissions=[leaders(evaluate(block!=j)) for j in range(6)], assignment=None)
