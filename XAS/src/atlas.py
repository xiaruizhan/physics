"""Read-only audit of acquisition evidence. An Atlas row is not a scan.

Do not derive detector availability from a sample name, NPZ, column count,
or the word 'raw'. Keep the original columns and provenance for local review.
"""
from collections import Counter, defaultdict
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import re
import stat

import numpy as np


VERSION = 'XAS-Atlas/1'
READOUT = {'detector_channels', 'detector_signal'}
GRAINS = {'datasets':'dataset', 'formats':'format', 'quality':'quality', 'channels':'channel',
          'facilities':'facility', 'forms':'form', 'structure':'structure', 'status':'status'}
ALIASES = dict(energy='energy', qexafs_energy='energy', energy_ev='energy', i0='incident',
               io='incident', it='transmitted', itrans='transmitted', ir='reference',
               iref='reference', irefer='reference', ifluor='fluorescence', fy='fluorescence',
               ff='fluorescence', tey='electron_yield', mu='mu', mutrans='mu_transmission',
               xmu='mu', mufluo='mu_fluorescence', mufluor='mu_fluorescence',
               murefer='mu_reference', measurement_time='time', counttime='time',
               time='time', deadtime='dead_time', norm='normalized',
               normalized_absorbance='normalized')


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def digest_source(root, relative, expected=''):
    p = (root / relative).resolve()
    require(p.is_relative_to(root.resolve()), 'outside Atlas workspace')
    # On macOS, accessing an evicted File Provider placeholder can block indefinitely.
    if getattr(p.stat(), 'st_flags', 0) & getattr(stat,'SF_DATALESS',0x40000000):
        raise FileNotFoundError('not resident locally')
    raw = p.read_bytes()
    digest = sha256(raw).hexdigest()
    require(not expected or expected == digest, 'SHA-256 mismatch: '+str(relative))
    return raw, digest


def evidence(fmt, form='scan', channel='unknown', quality='review', **fields):
    return dict(format=fmt, form=form, channel=channel, quality=quality,
                observables=[], **fields)


def station(meta):
    beam = meta.get('beamline.name','') or meta.get('beamline','')
    facility = meta.get('facility.name','') or meta.get('facility','')
    origin = 'header' if facility else ''
    token = re.split(r'[_\s]', beam)[0]
    if not facility and token in {'BSRF','APS','SSRL'}:
        facility, origin = token, 'beamline_prefix'
    return dict(facility=facility, beamline=beam, station_source=origin)


def numeric(lines):
    if not re.search(r"(?m)^[ \t]*[+\-.0-9]",lines):
        return None
    # loadtxt enforces uniform width, unlike an unchecked reshape of fromstring.
    try:
        a = np.loadtxt(StringIO(lines), ndmin=2)
    except ValueError:
        return None
    if a.shape[0] < 3 or a.shape[1] < 2 or not np.isfinite(a).all():
        return None
    return a


def detector_table(out, labels, a, axis='energy'):
    names = [ALIASES.get(k,k) for k in labels]
    out['labels'] = labels
    if (a is None or len(names) != a.shape[1] or len(set(names)) != len(names)
            or axis not in names or np.ptp(a[:,names.index(axis)]) == 0):
        out['issue'] = 'ambiguous_or_invalid_table'
        return out
    out['points'] = len(a)
    out['order'] = ('ascending' if np.all(np.diff(a[:,names.index(axis)]) > 0) else
                    'descending' if np.all(np.diff(a[:,names.index(axis)]) < 0) else 'mixed')
    active = {k for i,k in enumerate(names) if np.ptp(a[:,i]) > 0}
    out['observables'] = sorted(active & set(ALIASES.values()))
    science = ['transmitted','fluorescence','electron_yield']
    actual = [k for k in science if k in active]
    if actual:
        out['quality'] = 'detector_channels' if 'incident' in active else 'detector_signal'
        out['channel'] = ('multiple' if len(actual)>1 else
                          'transmission' if actual[0]=='transmitted' else actual[0])
        chosen = [axis] + (['incident'] if 'incident' in active else []) + actual
        if 'transmitted' in active and 'incident' in active:
            out['positive_transmission'] = bool(np.all(a[:,[names.index('incident'),
                                                             names.index('transmitted')]] > 0))
    else:
        choice = next((k for k in ('mu','mu_transmission','mu_fluorescence','normalized','spectrum')
                       if k in active), None)
        if not choice:
            out['issue'] = 'unknown_or_constant_signal'
            return out
        out.update(channel=choice, quality='secondary' if choice=='normalized' else 'spectrum')
        chosen = [axis,choice]
    signal = np.ascontiguousarray(a[:,[names.index(k) for k in chosen]],dtype='<f8')
    key = '|'.join(chosen).encode() + b'\0' + signal.tobytes()
    out['signal_sha256'] = sha256(key).hexdigest()
    return out


def parse_xdi(text):
    meta, columns = {}, {}
    repeated = False
    for line in text.splitlines():
        if not line.strip():
            continue
        if line.lstrip().startswith('# ///'):
            break
        if not line.lstrip().startswith('#'):
            break
        k, _, value = line.lstrip()[1:].strip().partition(':')
        k, value = k.strip().lower(), value.strip()
        meta[k] = value
        if match := re.fullmatch(r'column\.(\d+)', k):
            i = int(match[1])
            repeated |= i in columns
            columns[i] = value.split()[0].lower().split('(')[0] if value else ''
    out = evidence('XDI', **station(meta), start=meta.get('scan.start_time',''),
                   scan=meta.get('scan.number',''), sample=meta.get('sample.id',''), scan_uid=meta.get('scan.uid',''),
                   reference=meta.get('sample.reference') or meta.get('element.reference_material',''),
                   declared_mode=meta.get('beamline.scan_mode',''), axis=columns.get(1,''),
                   energy_header=meta.get('column.1',''))
    if repeated or not columns or sorted(columns) != list(range(1,len(columns)+1)):
        out['issue'] = 'column_sequence'
        return out
    labels = [columns[i] for i in sorted(columns)]
    if len(labels)==2 and labels[1] in ('fluorescence_emission','transmission','raw'):
        # Arbitrary units and no I0. Do not infer a count rate from a label.
        labels[1] = 'spectrum'
    return detector_table(out, labels, numeric(text))


def parse_9809(text):
    # Identify channels only where the acquisition mode AND channel modes agree.
    # No Bragg conversion, dark subtraction or gain correction is performed.
    fields = text.splitlines()[0].split()
    out = evidence('9809', form='angle_scan')
    if len(fields) < 3 or fields[0] != '9809':
        return out
    out.update(facility=fields[1], beamline=fields[2], station_source='header')
    if serial := re.search(r'Serial#(\S+)',text):
        out['serial'] = serial[1]
    angle = re.search(r'(?im)^\s*Angle\(c\)\s+Angle\(o\)\s+time/s[^\n]*\n'
                      r'\s*Mode\s+([^\n]+)\n\s*Offset\s+([^\n]+)\n',text)
    pts = re.search(r'Points\s*=\s*(\d+)',text,re.I)
    spacing = re.search(r'\bD\s*=\s*([\d.]+)\s*A\b',text,re.I)
    mode = re.search(r'(Transmission|Fluorescence|Aux input)\s*\(\s*\d+\)',text,re.I)
    if not (angle and pts and spacing and mode):
        out['issue'] = 'missing_9809_header'
        return out
    # Some beamline files have a final DOS end-of-file byte.
    a = numeric(text[angle.end():].rstrip().removesuffix('\x1a'))
    modes = angle[1].split()
    out.update(d_spacing_A=spacing[1], modes=modes, offsets=angle[2].split(),
               declared_mode=mode[1], declared_points=int(pts[1]))
    if (a is None or len(a) != int(pts[1]) or a.shape[1]-1 != len(modes)
            or modes[:3] != ['0','0','1'] or len(out['offsets']) != len(modes)):
        out['issue'] = '9809_shape'
        return out
    ch = {'transmission': ('2','it'), 'fluorescence': ('3','ifluor')}.get(mode[1].lower())
    if not ch or len(modes) < 4 or modes[3] != ch[0]:
        out['issue'] = 'ambiguous_9809_mode'
        return out
    labels = ['angle_c','angle_o','time','i0',ch[1]] + ['aux'+str(i) for i in range(5,a.shape[1])]
    return detector_table(out,labels,a,axis='angle_o')


def parse_specslab(text):
    out = evidence('SpecsLab XY',form='series')
    parts = re.split(r'(?m)^#\s*ColumnLabels:\s*',text)[1:]
    channels = []
    for label in ('Excitation Energy [eV]', 'TEY [A]'):
        blocks = [part.partition('\n')[2] for part in parts if label in part.partition('\n')[0]]
        if len(blocks) != 1:
            return out
        a = numeric(blocks[0])
        if a is None or a.shape[1]!=2:
            return out
        channels.append(a)
    if not np.array_equal(channels[0][:,0],channels[1][:,0]):
        return out
    return detector_table(out,['energy','tey'],np.stack([x[:,1] for x in channels],axis=1))


def parse_source(name, raw, meta):
    suffix = Path(name).suffix.lower()
    if suffix in {'.npz','.hdf5','.xlsx','.json'}:
        return evidence(suffix[1:].upper(), 'container')
    text = raw.decode('utf-8-sig',errors='replace')
    if text.lstrip().startswith('9809 '):
        return parse_9809(text)
    if suffix == '.xy' and 'SpecsLab' in text[:100]:
        return parse_specslab(text)
    if suffix in {'.xd','.xxdi','.xdi'} or re.search(r'(?mi)^#\s*Column\.1:',text):
        return parse_xdi(text)
    if text.startswith('SSRL') and 'EXAFS Data Collector' in text:
        out = evidence('SSRL',facility='SSRL',station_source='header')
        block = re.search(r'Data:\s*([^\r\n]+(?:\r?\n[^\r\n]+)*)\r?\n\r?\n',text)
        if block:
            labels = [k.strip().lower().replace('achieved energy','energy') for k in block[1].splitlines()]
            return detector_table(out,labels,numeric(text[block.end():]))
        return out
    if text.startswith('#posX') and 'Fluo-Ketek1' in text[:500]:
        labels = text.splitlines()[0][1:].lower().split()
        labels[labels.index('fluo-ketek1')] = 'ifluor'
        return detector_table(evidence('Ketek',form='series'),labels,numeric(text),axis='posx')
    for pattern,fmt,kwargs in [
        (r'qexafs_energy\s+', 'QEXAFS',dict(facility='Diamond',beamline='B18')
         if 'Diamond Light Source' in text and 'B18-CORE' in text else {}),
        (r'Energy\s+Io\s+FY\b', 'LUCIA',dict(facility='SOLEIL',beamline='LUCIA')
         if 'LUCIA / SOLEIL' in text else {}),
        (r'energy\s+i0\s+it\s+ir\b', 'QAS',dict(facility='NSLS-II',beamline='QAS')
         if '# Facility: NSLS-II' in text and '# Beamline: QAS' in text else {}),
        (r'Energy\(eV\)\s+Time\(s\)\s+I0\b','DCM',{})]:
        match = re.search(r'(?im)^#\s*('+pattern+r'[^\n]*)\n',text)
        if match:
            out = evidence(fmt, **kwargs)
            if kwargs:
                out['station_source'] = 'header'
            if fmt=='LUCIA':
                marks = [re.search(r'(?mi)^#\s*'+k+r'\s*:\s*([^\r\n]+)',text)
                         for k in ('TARGET','Date','Horizontal','Vertical','Depth','Rotation','Scan N.')]
                if all(marks):
                    out['location_key'] = sha256('|'.join(m[1].strip() for m in marks[:6]).encode()).hexdigest()
                    out['scan'] = marks[-1][1].strip()
            labels = [s.lower().split('(')[0] for s in match[1].split()]
            return detector_table(out,labels,numeric(text[match.end():]))
    if text.lower().startswith(('energy_ev','energiy_ev')) and meta.get('channel_name'):
        # 14959531, README_v2.txt defines I0 and each sample column as It.
        labels = text.splitlines()[0].split()
        if 'I0' in labels and meta['channel_name'] in labels:
            labels[0]='energy_ev'
            labels[labels.index(meta['channel_name'])]='it'
            return detector_table(evidence('XAFS DAT',form='column'),
                                  [k.lower() for k in labels],numeric(text.partition('\n')[2]))
    if '[EX_BEGIN]' in text:
        text = text.partition('[EX_BEGIN]')[2].partition('[EX_END]')[0]
    if text.startswith('E\tIntensity'):
        text = text.partition('\n')[2]
    if '#N/A' in text:
        text = '\n'.join(line for line in text.splitlines() if '#N/A' not in line)
    if 'AVERAGED SPECTRUM' in text or 'avg of' in text[:800]:
        return evidence('averaged text','average','mu','secondary')
    a = numeric(text.replace(',', ' '))
    out = evidence(suffix.lstrip('.').upper() or 'text')
    if a is not None and a.shape[1]==2:
        return detector_table(out,['axis','spectrum'],a,axis='axis')
    if a is not None and text.startswith('# energy mu dmude'):
        return detector_table(out,['energy','mu','dmude'],a)
    out['issue'] = 'unrecognized_layout'
    return out


def record_key(row):
    """Byte identity, with explicit selectors for multi-curve containers."""
    return (row['sha256'],row.get('selector','')) if row.get('sha256') else None


def duplicate_stats(rows, key=record_key):
    bins = defaultdict(list)
    for r in rows:
        if tag := key(r):
            bins[tag].append(r)
    repeated = [group for group in bins.values() if len(group)>1]
    cross = [g for g in repeated if len({r['dataset'] for r in g})>1]
    return dict(eligible=sum(map(len,bins.values())), unique=len(bins),
                groups=len(repeated), excess_records=sum(len(g)-1 for g in repeated),
                cross_dataset_groups=len(cross),
                cross_dataset_records=sum(map(len,cross)))


def dist(rows, key):
    return dict(sorted(Counter(r.get(key) or 'unknown' for r in rows).items()))


def coverage(rows):
    paired = [r for r in rows if r['quality']=='detector_channels']
    return dict(xas=len(rows), with_channels=len(paired),
                readout=len([r for r in rows if r['quality'] in READOUT]),
                traceable_facility=sum(bool(r.get('facility')) for r in rows),
                with_candidates=sum(bool(r.get('candidates')) for r in rows),
                paired=sum(bool(r.get('pair')) for r in rows),
                with_simulations=sum(bool(r.get('links')) for r in rows),
                paired_channels=sum(bool(r.get('pair')) for r in paired),
                hashed=sum(bool(r.get('sha256')) for r in rows))


def summarize(all_rows):
    require(len({r['id'] for r in all_rows})==len(all_rows), 'duplicate Atlas key')
    rows = [r for r in all_rows if r['technique']!='EELS']
    by_source = defaultdict(list)
    by_light = defaultdict(list)
    loc = defaultdict(set)
    for r in rows:
        by_source[r['dataset']].append(r)
        by_light[r.get('facility') or 'unknown'].append(r)
        if r.get('location_key') and r['quality'] in READOUT:
            loc[r['location_key']].add(r.get('scan'))
    counts = coverage(rows)
    exact = duplicate_stats(rows)
    channels = [r for r in rows if r['quality']=='detector_channels']
    counts.update(records=len(all_rows),eels=len(all_rows)-len(rows),
                  unique_files=len({r['sha256'] for r in rows if r.get('sha256')}),
                  exact_duplicate_groups=exact['groups'],
                  unique_channel_records=duplicate_stats(channels)['unique'],
                  unique_channel_signals=duplicate_stats(channels,lambda r:r.get('signal_sha256'))['unique'],
                  metadata_with_channels=sum(r['status']=='metadata' for r in channels),
                  positive_transmission=sum(bool(r.get('positive_transmission')) for r in channels),
                  linked_spectra=sum(len(r.get('links',())) for r in rows),
                  distinct_candidates=len({c for r in rows for c in r.get('candidates',())}),
                  fully_raw_confirmed=0)
    members = [m for r in rows for m in r.get('upstream',())]
    angle = [m for m in members if m['format']=='9809' and m['quality']=='detector_channels']
    primary = {r['sha256'] for r in rows if r.get('sha256')}
    extra = {m['sha256']:m for m in angle if m['sha256'] not in primary}
    linked = [r for r in rows if r['quality']!='detector_channels' and any(
        m.get('sha256') in extra and m['role']=='sample' for m in r.get('upstream',()))]
    upstream = dict(nims_members=len(members), member_formats=dist(members,'format'),
                    additional_sample_records=len(linked),
                    additional_paired_records=sum(bool(r.get('pair')) for r in linked),
                    additional_by_facility=dist(extra.values(),'facility'),
                    member_quality=dist(members,'quality'), roles=dist(members,'role'),
                    nims_detector_members=len(angle),
                    unique_detector_files=len({m['sha256'] for m in angle}),
                    additional_detector_files=len({m['sha256'] for m in angle}-primary),
                    additional_sample_detector_files=len({m['sha256'] for m in angle
                        if m['role']=='sample'}-primary),
                    unique_files=len({m['sha256'] for m in members if m.get('sha256')}),
                    nims_missing=sum(not m.get('sha256') for m in members))
    out = dict(version=VERSION,counts=counts,upstream=upstream,
               pair_confidence=dist([r['pair'] for r in rows if r.get('pair')],'confidence'),
               channel_pair_confidence=dist([r['pair'] for r in channels if r.get('pair')],'confidence'),
               review_reasons=dist([r for r in rows if r['quality']=='review'],'issue'),
               duplicates=dict(exact=exact,
                   signal=duplicate_stats(rows, lambda r:r.get('signal_sha256')),
                   same_position_series=sum(len(g)>1 for g in loc.values()),
                   same_position_scans=sum(len(g) for g in loc.values() if len(g)>1)),
               sources={k:coverage(v) for k,v in sorted(by_source.items())},
               light_sources={k:coverage(v) for k,v in sorted(by_light.items())},
               observables=dict(sorted(Counter(k for r in rows for k in r.get('observables',())).items())),
               **{k:dist(rows,v) for k,v in GRAINS.items()})
    verify(out)
    return out


def verify(out):
    require(out['version']==VERSION,'unsupported Atlas report')
    counts = out['counts']
    n = counts['xas']
    require(counts['records']==n+counts['eels'] and n>0,'scope')
    for k in [*GRAINS, 'observables','counts']:
        d = out[k]
        require(all(type(v) is int and 0<=v for v in d.values()), k+' invalid count')
        if k in GRAINS:
            require(sum(d.values())==n,k+' margin')
    for k,target in [('sources','datasets'),('light_sources','facilities')]:
        group = out[k]
        require({i:r['xas'] for i,r in group.items()}==out[target],k+' coverage')
        for metric in coverage([]):
            require(all(type(r[metric]) is int and 0<=r[metric]<=r['xas'] for r in group.values())
                    and sum(r[metric] for r in group.values())==counts[metric],k+' '+metric)
    q = out['quality']
    require(counts['with_channels']==q.get('detector_channels',0)
            and counts['readout']==sum(q.get(k,0) for k in READOUT)
            and counts['traceable_facility']==n-out['facilities'].get('unknown',0)
            and counts['positive_transmission']<=counts['with_channels']
            and counts['paired_channels']<=min(counts['with_channels'],counts['paired'])
            and counts['fully_raw_confirmed']==0, 'evidence')
    for k in ['exact','signal']:
        d = out['duplicates'][k]
        require(0<=d['cross_dataset_groups']<=d['groups']<=d['excess_records']
                and d['groups']<=d['unique']
                and d['unique']+d['excess_records']==d['eligible']<=n,k+' duplication')
    d = out['duplicates']['exact']
    require(counts['hashed']==d['eligible'] and counts['unique_files']<=d['unique']
            and counts['unique_channel_records']<=counts['with_channels']
            and counts['exact_duplicate_groups']==d['groups'],'hash margin')
    require(sum(out['pair_confidence'].values())==counts['paired']
            and sum(out['channel_pair_confidence'].values())==counts['paired_channels']
            and sum(out['review_reasons'].values())==q.get('review',0)
            and counts['unique_channel_signals']<=counts['with_channels']
            and counts['metadata_with_channels']<=out['status'].get('metadata',0),
            'source details')
    u = out['upstream']
    require(sum(u['additional_by_facility'].values())==u['additional_detector_files']
            and 0<=u['additional_paired_records']<=u['additional_sample_records']<=n
            and all(sum(u[k].values())==u['nims_members'] for k in ['member_formats','member_quality','roles'])
            and 0<=u['additional_sample_detector_files']<=u['additional_detector_files']
            <=u['unique_detector_files']<=u['nims_detector_members']<=u['nims_members']
            and u['unique_files']+u['nims_missing']<=u['nims_members'],'upstream')
