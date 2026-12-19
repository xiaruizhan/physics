"""LUCIA fluorescence readout repeatability. Local raw files or public-summary checks."""
import argparse
from collections import Counter, defaultdict
from io import StringIO
import json
from pathlib import Path

import numpy as np

from experiments.atlas_check import mayotte_blobs
from src.atlas import digest_source, summarize
from src.repeats import compare, describe, parse, qualify, require, verify, in_scan_band, contrast, shared_floor


ATLAS = Path(__file__).resolve().parents[1]/'results'/'atlas.json'


def compute(root, index):
    with index.open(encoding='utf-8') as file:
        entries = [json.loads(line) for line in file]
    report = json.loads(ATLAS.read_text(encoding='utf-8'))
    require(summarize(entries)==report,'index/report disagreement')
    rows = [r for r in entries if r.get('facility')=='SOLEIL' and r.get('beamline')=='LUCIA']
    series = defaultdict(list)
    for r in rows:
        if r.get('location_key'):
            series[r['location_key']].append(r)
    candidates = {k:v for k,v in series.items() if len({r['scan'] for r in v})>=2}
    require(len(candidates)==report['duplicates']['same_position_series'],'candidate groups')

    conflicts = Counter()
    parsed, failures, packed = {}, {}, None
    for r in rows:
        try:
            raw, _ = digest_source(root,r['path'],r['sha256'])
        except FileNotFoundError:
            if packed is None:
                packed = mayotte_blobs(root.resolve())
            raw = packed[r['sha256']]
        if r['quality']!='detector_channels':
            failures[r['id']] = 'table'
            continue
        text = raw.decode('utf-8-sig',errors='replace')
        a = np.loadtxt(StringIO(text),ndmin=2)
        # Count conflicts even when a separate acquisition guard also fails.
        if not in_scan_band(r['absorber'],r['edge'],a[:,0]):
            conflicts['all'] += 1
            if r.get('location_key') in candidates:
                conflicts['candidate'] += 1
        try:
            s = parse(text,r['absorber'],r['edge'])
        except ValueError as exc:
            failures[r['id']] = str(exc)
            continue
        if r.get('location_key'):
            require(s.location==r['location_key'] and str(s.number)==r['scan'],'header mismatch')
        parsed[r['id']] = s

    primary, flags = Counter(), Counter()
    first, extended, extended_first, identities = [], [], [], set()
    anchors = {'S':(2476.,2481.7),'Fe':(7112.,7114.)}
    bounds = []
    contrasts = defaultdict(list)
    late = defaultdict(list)
    series = defaultdict(list)
    stratified = {k:defaultdict(list) for k in ('by_element','by_window','by_deadtime')}
    accepted_files = 0
    max_error = 0.
    for v in candidates.values():
        bad = [r['id'] for r in v if r['id'] in failures]
        scans = sorted([parsed[r['id']] for r in v if r['id'] in parsed],key=lambda s:s.number)
        reasons = ['table'] if bad else qualify(scans)
        if reasons:
            primary[reasons[0]] += 1
            flags.update(reasons)
            continue
        digests = {r['signal_sha256'] for r in v}
        require(not digests & identities,'same packet in different accepted series')
        identities.update(digests)
        accepted_files += len(scans)
        max_error = max(max_error,*(s.correction_error for s in scans))
        a,b = scans[:2]
        pair = compare(a,b)
        first.append(pair)
        if (floor := shared_floor(a,b)) is not None:
            bounds.append(floor)
        if len(scans)>2:
            extended_first.append(pair)
            extended.append(compare(a,scans[-1]))
        if a.element in anchors:
            values = [contrast(s,anchors[a.element]) for s in scans]
            if all(v is not None for v in values):
                contrasts[a.element].append(values[1]-values[0])
                if len(values)>2:
                    late[a.element].append(values[-1]-values[0])
                    series[a.element].append(values[1]-values[0])
        stratified['by_element'][a.element].append(pair)
        stratified['by_window']['single_range' if len(a.recipe)==1 else 'multiple_ranges'].append(pair)
        stratified['by_deadtime']['below_30' if pair['peak_deadtime_pct']<30 else 'at_least_30'].append(pair)

    files = sum(map(len,candidates.values()))
    result = dict(version='XAS-LUCIA/1', parent=report['version'],
                  source_files=len(rows), channels=sum(r['quality']=='detector_channels' for r in rows),
                  source_parse_failures=dict(Counter(failures.values())),
                  candidate_groups=len(candidates), candidate_files=files,
                  all_edge_conflicts=conflicts['all'],candidate_edge_conflicts=conflicts['candidate'],
                  accepted_groups=len(first),accepted_files=accepted_files,
                  excluded_files=files-accepted_files,excluded_groups=sum(primary.values()),
                  exclusion_flags=dict(flags),excluded_primary=dict(primary),
                  deadtime_formula_max_error=max_error,
                  shared_response_bound=dict(groups=len(bounds),**dict(zip(
                      ('q10','median','q90'),np.quantile(bounds,[.1,.5,.9]).tolist(),strict=True))),
                  first_pair=describe(first),extended=describe(extended),
                  extended_first_pair=describe(extended_first),
                  extended_larger_rms=sum(b['response_rms']>a['response_rms']
                    for a,b in zip(extended_first,extended,strict=True)),
                  contrast={k:dict(energy_eV=list(anchors[k]), groups=len(v),
                            positive=sum(x>0 for x in v), median_change=float(np.median(v)),
                            long_groups=len(late[k]), long_positive=sum(x>0 for x in late[k]),
                            long_first_pair=float(np.median(series[k])) if series[k] else None,
                            long_first_last=float(np.median(late[k])) if late[k] else None)
                            for k,v in contrasts.items()},
                  **{k:{name:describe(group) for name,group in groups.items()}
                     for k,groups in stratified.items()})
    verify(result)
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument('--verify',type=Path)
    mode.add_argument('--atlas-root',type=Path)
    p.add_argument('--index',type=Path)
    p.add_argument('--output',type=Path)
    args=p.parse_args()
    if args.verify:
        if args.output or args.index:
            p.error('--verify checks a public summary only')
        verify(json.loads(args.verify.read_text(encoding='utf-8')))
        print('LUCIA summary margins OK')
        return
    if not args.index:
        p.error('supply the private Atlas --index')
    text = json.dumps(compute(args.atlas_root,args.index),sort_keys=True,indent=2,allow_nan=False)+'\n'
    if args.output:
        args.output.write_text(text,encoding='utf-8')
    else:
        print(text,end='')


if __name__=='__main__':
    main()
