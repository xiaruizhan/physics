"""Necessary conditions on externally reviewed records. Never grants scientific approval."""
import math
import numpy as np
from .currents import vectors


def identify(target, hypotheses, tolerance):
    """Pointwise compatibility with a supplied simultaneous envelope.

    This is a bounded-error test, not a posterior or an independent truth label.
    Tolerances include the instrument and model uncertainty on a common native grid.
    """
    if not hypotheses:
        raise ValueError('no candidates supplied')
    y, eps, *curves = vectors(target,tolerance,*hypotheses.values())
    if np.any(eps<=0):
        raise ValueError('positive predeclared uncertainty required')
    discrepancies = {k:float(np.max(abs(pred-y)/eps))
                     for k,pred in zip(hypotheses,curves,strict=True)}
    possible = sorted(k for k,x in discrepancies.items() if x<=1+8*np.finfo(float).eps)
    status = ('outside-set','single-compatible','ambiguous')[min(2,len(possible))]
    return dict(state=status, compatible=possible, max_ratio=discrepancies, truth=None)


def performance(candidate, references):
    """One sample and one matched block of trials. Assumes supplied reviews are authentic."""
    issues = set()
    refs = ('FEFF','FDMNES')
    if len(references)!=2 or {r.get('variant') for r in references}!=set(refs):
        issues.add('missing_classic')
    if not candidate.get('variant') or candidate.get('variant') in refs:
        issues.add('candidate')
    for r in [candidate,*references]:
        for k in ('sample','resource','protocol','common_operator','grid','detector'):
            if not r.get(k) or r.get(k)!=candidate.get(k):
                issues.add(k)
        if r.get('extent')!='structure-to-detector' or r.get('detector') not in ('It','If','Iy'):
            issues.add('sample_signal')
        if r.get('truth')!='independent' or r.get('adjusted_on_target') is not False:
            issues.add('leakage')
        for k in ('held_out','verified','quality','cold','full_cost'):
            if r.get(k) is not True:
                issues.add(k)
        times = r.get('time_s')
        if (not isinstance(times,list) or len(times)<10 or len(times)!=len(candidate.get('time_s') or [])
                or any(type(x) not in (int,float) or not math.isfinite(x) or x<=0 for x in times)):
            issues.add('timing')
    ratios = {}
    if not issues:
        for ref in references:
            ratios[ref['variant']]=[a/b for a,b in zip(ref['time_s'],candidate['time_s'],strict=True)]
    floor=min((min(a) for a in ratios.values()), default=None)
    return dict(target=100, minimum_ratio=floor, ratios=ratios, issues=sorted(issues),
                criterion_met=(floor is not None and math.isfinite(floor) and floor>=100))
