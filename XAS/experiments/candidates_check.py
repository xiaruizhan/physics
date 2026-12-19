"""Join Atlas candidates to the local MP snapshot, then screen TiO2 without shifts."""
import argparse
from collections import Counter, defaultdict
from contextlib import closing
import gzip
from hashlib import sha256
import io
import json
import math
from pathlib import Path
import sqlite3
import zipfile

import numpy as np
from src.candidates import compare, archive_identity, fingerprint, linked_record, signal, leaders, WINDOW

PHASES = {'I4_1/amd':'Anatase', 'P4_2/mnm':'Rutile', 'Pbca':'Brookite'}
BMM = 'outputs/high_confidence_pairs/external_nist_bmm_pool_v01/raw/Ti'
EXTRA = 'd49d4b68695f01f843f003248fd803c53fb78fd2caf43263c06802ac28013dd0.json'


def load_records(index):
    with index.open() as stream:
        return [r for r in map(json.loads,stream) if r['technique']!='EELS']


def safe(root, rel):
    p = (root/rel).resolve()
    if not p.is_relative_to(root.resolve()):
        raise ValueError('source outside supplied data root')
    return p


def targets(r):
    return [(mid.removeprefix('mp-'),r['absorber'],r['edge']) for mid in r['candidates']]


def load_mp(root,wanted):
    uri = (root/'xas_atlas/.data/mp.sqlite').resolve().as_uri()+'?mode=ro&immutable=1'
    shards = defaultdict(dict)
    with closing(sqlite3.connect(uri,uri=True)) as db:
        crc = dict(db.execute('select member,crc from archive_members'))
        query = ("select material,absorber,edge,id,locator from spectra "
                 "where technique='XANES' and status='curve'")
        for task,atom,edge,ident,locator in db.execute(query):
            key = (task,atom,edge)
            if key not in wanted:
                continue
            loc = json.loads(locator)
            if ident!=f'mp:{task}-XANES-{atom}-{edge}' or loc['type']!='archive':
                raise ValueError('malformed index')
            member, n = loc['member'], loc['line']
            if n<0 or n in shards[member]:
                raise ValueError('ambiguous archive locator')
            shards[member][n] = key
    found, skipped = {}, {}
    with zipfile.ZipFile(root/'mp-xas.zip') as archive:
        for member, rows in sorted(shards.items()):
            if archive.getinfo(member).CRC!=crc[member]:
                raise ValueError('inconsistent shard version')
            lines = gzip.decompress(archive.read(member)).splitlines()
            for i,key in rows.items():
                if key in found or key in skipped:
                    raise ValueError('duplicate task in index')
                doc = json.loads(lines[i])
                archive_identity(doc,key)
                x, y = doc['spectrum']['x'], doc['spectrum']['y']
                try:
                    h = fingerprint(x,y)
                except ValueError as exc:
                    skipped[key]=str(exc)
                    continue
                found[key]=dict(fingerprint=h)
                if key[1:]==('Ti','K') and doc['formula_pretty']=='TiO2':
                    sg = doc['symmetry']['symbol']
                    found[key].update(symbol=sg, phase=PHASES.get(sg), sha256=sha256(lines[i]).hexdigest(),
                                      x=x,y=y)
    return found, skipped


def coverage(records, root, mp):
    stats, collisions, details, spec_ids = Counter(), {}, {}, set()
    for r in records:
        if not (r['candidates'] or r['links']):
            continue
        docs = [(k['id'],json.loads(safe(root,k['path']).read_text())) for k in r['links']]
        local = linked_record(r,docs)
        spec_ids.update(d['spectrum_id'] for _,d in docs)
        stats['links']+=len(docs)
        stats['linked_records']+=bool(docs)
        if local['collisions']:
            collisions[r['id']] = local['collisions']
        found = {mid:mp[k]['fingerprint'] for mid,k in zip(r['candidates'],targets(r),strict=True) if k in mp}
        n, distinct = len(found), len(set(found.values()))
        state = 'none' if not n else ('full' if n==len(r['candidates']) else 'partial')
        stats[state]+=1
        stats['records']+=1
        stats['multiple_distinct']+=distinct>=2
        stats['duplicate_xanes_records']+=n>distinct
        if r['quality']=='detector_channels' and not r['pair'] and distinct>=2:
            stats['unpaired_channels_multiple']+=1
            stats['unpaired_channels_complete']+=state=='full' and n==distinct
        details[r['id']]=dict(available=list(found),distinct=distinct,links=local)
    stats['link_ids']=len(spec_ids)
    return dict(counts=dict(stats), collisions=collisions),details


def parse_xdi(raw,fields):
    header={}
    for l in raw.decode('utf-8-sig').splitlines():
        if l.startswith('#'):
            k, _, v=l[1:].partition(':')
            header[k.strip()]=v.strip()
    cols=[header[f'Column.{i+1}'].split()[0].lower() for i in range(len(fields))]
    data=np.loadtxt(io.BytesIO(raw))
    if cols!=fields or data.ndim!=2 or data.shape[1]!=len(fields) or not np.all(np.isfinite(data)):
        raise ValueError('unexpected fields')
    return header,data


def screen(root,r,bank,materials):
    raw=safe(root,r['path']).read_bytes()
    mode=r['channel']
    fields=['energy','mu','i0','itrans' if mode=='transmission' else 'ifluor','irefer']
    h,t=parse_xdi(raw,fields)
    if (r['sha256']!=sha256(raw).hexdigest() or h['Sample.formula']!='TiO2' or
            h['Element.symbol']!='Ti' or h['Element.edge']!='K' or
            h['Facility.name']!=r['facility'] or len(t)!=r['points']):
        raise ValueError('inconsistent source')
    y=signal(mode,t[:,2],t[:,3])
    result=compare(t[:,0],y,bank)
    label=h['Sample.name']
    named={k:v for k,v in result['cosine'].items() if materials[k]['phase']}
    if label not in PHASES.values():
        raise ValueError('unexpected phase name')
    upstream=None
    if r['facility']=='NSLS-II':
        bmm=(root/BMM/f'Ti-K-{label}.xdi').read_bytes()
        b,u=parse_xdi(bmm,['energy','requested_energy','measurement_time','mutrans','i0','itrans','irefer'])
        if not np.array_equal(t[:,[0,2,3,4]],u[:,[0,4,5,6]]):
            raise ValueError('different upstream values')
        upstream=dict(uid=b['Scan.uid'],identical_rows=len(t),sha256=sha256(bmm).hexdigest())
    result.update(label=label, facility=r['facility'], mode=mode, date=r['start'],
                  original_sha256=r['sha256'], doi=h['Publication.DOI'], upstream=upstream,
                  restricted_first=leaders(named), score_order_stable=all(o==result['first'] for o in result['omissions']))
    return result


def summarize(rows,mats):
    out={}
    for facility in sorted({r['facility'] for r in rows.values()}):
        group=[r for r in rows.values() if r['facility']==facility]
        def n(field):
            return sum(len(r[field])==1 and mats[r[field][0]]['phase']==r['label'] for r in group)
        out[facility]=dict(scans=len(group),labels=len({r['label'] for r in group}),
                           first_matches=n('first'),restricted_matches=n('restricted_first'),
                           stable=sum(r['score_order_stable'] for r in group),
                           center_matches=n('center_first'))
    return out


def compute(root,index,details=None):
    records=load_records(index)
    wanted={k for r in records for k in targets(r)}
    mp, invalid=load_mp(root,wanted)
    stats,private=coverage(records,root,mp)
    stats.update(requested=len(wanted), usable=len(mp), invalid=dict(Counter(invalid.values())),
                 missing=len(wanted)-len(mp)-len(invalid))
    scans=[r for r in records if (r['dataset'],r['formula'],r['absorber'],r['edge'],r['quality'])==
           ('canada','TiO2','Ti','K','detector_channels') and not r['pair']]
    if len(scans)!=7 or any(targets(r)!=targets(scans[0]) for r in scans):
        raise ValueError('unexpected test set')
    extra=(root/'.cache/canonical_xas'/EXTRA).read_bytes()
    supplemental={d['material_id']:d for d in json.loads(extra)['data']}
    mats,bank={},{}
    for key in targets(scans[0]):
        mid='mp-'+key[0]
        if key not in mp:
            d=supplemental[mid]
            if d['formula_pretty']!='TiO2' or not d['structure']['sites']:
                raise ValueError('missing candidate structure')
            mats[mid]=dict(symbol=d['symmetry']['symbol'],phase=None,sha256=sha256(extra).hexdigest(),
                           fingerprint=None)
        else:
            data=mp[key]
            mats[mid]={k:v for k,v in data.items() if k not in ('x','y')}
            bank[mid]=data['x'],data['y']
    rows={r['id']:screen(root,r,bank,mats) for r in scans}
    result=dict(scope='retrospective-screen', assignment=None, window_eV=list(WINDOW),
                coverage=stats, candidates=mats, rows=rows, summary=summarize(rows,mats))
    verify(result)
    if details:
        details.write_text(json.dumps(private,sort_keys=True,allow_nan=False)+'\n')
    return result


def verify(doc):
    def require(ok):
        if not ok:
            raise ValueError('invalid candidate evidence')
    cover=doc['coverage']
    stats=cover['counts']
    require(doc['scope']=='retrospective-screen' and doc['assignment'] is None and doc['window_eV']==list(WINDOW))
    require(cover['requested']==cover['usable']+cover['missing']+sum(cover['invalid'].values()))
    require(stats['records']==sum(stats[k] for k in ('none','partial','full')))
    require(stats['unpaired_channels_complete']<=stats['unpaired_channels_multiple']<=stats['multiple_distinct'])
    require(all(len(set(g))==len(g)>1 for c in cover['collisions'].values() for g in c))
    mats, rows=doc['candidates'],doc['rows']
    good={m for m,d in mats.items() if d['fingerprint']}
    require(len(mats)==9 and len(good)==8 and len({mats[m]['fingerprint'] for m in good})==8)
    require(len(rows)==7 and len({r['original_sha256'] for r in rows.values()})==7)
    for row in rows.values():
        require(row['assignment'] is None and len(row['omissions'])==6)
        require(row['points']>=12 and WINDOW[0]<=row['range_eV'][0]<row['range_eV'][1]<=WINDOW[1])
        require(all(len(o)>0 and set(o)<=good for o in row['omissions']))
        require(row['score_order_stable']==all(o==row['first'] for o in row['omissions']))
        for metric,key in [('cosine','first'),('center_only','center_first')]:
            d=row[metric]
            require(set(d)==good and all(-1<=v<=1 for v in d.values()) and leaders(d)==row[key])
        require(row['restricted_first']==leaders({m:v for m,v in row['cosine'].items() if mats[m]['phase']}))
        a,b=sorted(row['cosine'].values(),reverse=True)[:2]
        require(math.isclose(row['margin'],a-b,abs_tol=1e-12))
    require(doc['summary']==summarize(rows,mats))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--atlas-root',type=Path,required=True)
    parser.add_argument('--index',type=Path,required=True)
    parser.add_argument('--details',type=Path,help='optional private per-record coverage')
    args=parser.parse_args()
    print(json.dumps(compute(args.atlas_root,args.index,args.details),sort_keys=True,indent=2,allow_nan=False))
