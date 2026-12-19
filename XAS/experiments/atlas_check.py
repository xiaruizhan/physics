"""Rebuild an acquisition audit locally or verify its public margins offline."""
import argparse
from collections import defaultdict
import csv
import json
from pathlib import Path
import os
import re
import subprocess
import tempfile
from hashlib import sha256
import sqlite3

from src.atlas import (digest_source, evidence, parse_source, require, station,
                       summarize, verify, record_key)

POOL = Path('outputs/high_confidence_pairs')
NIMS = POOL/'external_nims_fileset_pool_v01'
JAPAN = Path('源数据/日本/nims_mdr_xdi')
SQL = """SELECT id,dataset,technique,status,absorber,edge,formula,locator,detail
         FROM spectra WHERE kind='experiment' ORDER BY id"""


def clean(value):
    return '' if str(value).strip().lower() in {'none','n/a','null','nims mdr'} else value


def mayotte_blobs(root):
    """Read a pinned local object pack when cloud placeholders lack bytes.

    The source checkout HEAD/config can themselves be evicted. Use a disposable
    read context pointing only at resident objects, with no remote or checkout.
    """
    objects = (root/POOL/'external_assets_v02/mayotte_xanes_source/.git/objects')
    if not (objects/'pack').is_dir():
        return {}
    import stat
    if any(getattr(p.stat(),'st_flags',0) & getattr(stat,'SF_DATALESS',0x40000000)
           for p in objects.rglob('*')):
        return {}
    with (root/POOL/'external_mayotte_pool_v01/mayotte_manifest.csv').open(encoding='utf-8-sig') as f:
        records = list(csv.DictReader(f))
    commit = records[0]['source_commit']
    require(re.fullmatch(r'[0-9a-f]{40}',commit) and all(
            r['source_commit']==commit and re.fullmatch(r'xas/[^\r\n]+',r['source_path'])
            for r in records),'Mayotte member identity')
    env = dict(PATH=os.environ['PATH'], GIT_CONFIG_NOSYSTEM='1', GIT_CONFIG_GLOBAL=os.devnull,
               GIT_OBJECT_DIRECTORY=str(objects), GIT_OPTIONAL_LOCKS='0', GIT_NO_LAZY_FETCH='1')
    requests = ''.join(commit+':'+r['source_path']+'\n' for r in records).encode()
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp)/'HEAD').write_text(commit+'\n')
        (Path(tmp)/'refs').mkdir()
        proc = subprocess.run(['git','--git-dir',tmp,'cat-file','--batch'],cwd=tmp,
                              env=env,input=requests,capture_output=True,check=True)
    result = {}
    offset = 0
    for r in records:
        end = proc.stdout.index(b'\n',offset)
        header = proc.stdout[offset:end].split()
        require(len(header)==3 and header[1]==b'blob','missing Mayotte blob')
        raw = proc.stdout[end+1:end+1+int(header[2])]
        require(sha256(raw).hexdigest()==r['source_sha256'],'Mayotte digest mismatch')
        result[r['source_sha256']] = raw
        offset = end + 2 + len(raw)
    return result


class Reader:
    def __init__(self, root):
        self.root = root.resolve()
        self.cache = {}
        self.mayotte = None

    def read(self, path, meta, expected='', selector=''):
        path = Path(path)
        key = (path,selector if meta.get('channel_name') else '')
        if key not in self.cache:
            packed = False
            try:
                raw, digest = digest_source(self.root,path,expected)
            except FileNotFoundError:
                if path.is_relative_to(POOL/'external_mayotte_pool_v01') and self.mayotte is None:
                    self.mayotte = mayotte_blobs(self.root)
                if self.mayotte and expected in self.mayotte:
                    raw, digest = self.mayotte[expected], expected
                    packed = True
                else:
                    return dict(evidence('missing','unknown'),path=str(path),declared_sha256=expected,
                                issue='not_resident' if (self.root/path).exists() else 'missing_source')
            if meta.get('spectra_id'):
                data = json.loads(raw)['data']
                require(str(data['spectra_id'])==meta['spectra_id'],'BSRF record ID')
                require(len(data['spectra_x'])==len(data['spectra_y'])>2,'BSRF spectrum')
                item = evidence('JSON','scan','spectrum','spectrum',**station(data))
            elif meta.get('technique')=='EELS':
                item = evidence(path.suffix.upper().lstrip('.'),'EELS')
            else:
                item = parse_source(str(path),raw,meta)
            if packed:
                item['local_blob'] = meta['source_commit']+':'+meta['source_path']
            self.cache[key] = dict(item,path=str(path),sha256=digest)
        record = self.cache[key].copy()
        require(not expected or expected==record['sha256'],'mismatch for shared file')
        if selector:
            record['selector'] = selector
        return record

    def nims(self):
        members = defaultdict(list)
        with (self.root/NIMS/'nims_fileset_manifest.csv').open(encoding='utf-8-sig') as f:
            for row in csv.DictReader(f):
                rec = self.read(NIMS/row['raw_path'],row,row['source_sha256'])
                rec.update(fileset=row['source_fileset_id'],role=row['measurement_role'],
                           listed_facility=row['facility'],listed_beamline=row['beamline'],
                           declared_detection=row['detection'],doi=row['doi'])
                members[row['uuid']].append(rec)
        return members

    def japan(self, uid, meta, members):
        folder = JAPAN/uid
        raw = sorted((self.root/folder).glob('spectrum_source.*'))
        require(len(raw)<=1,'ambiguous NIMS primary')
        candidates = [m for m in members if m['role']=='sample' and m.get('sha256')]
        if raw:
            rec = self.read(raw[0].relative_to(self.root),meta)
        elif len(candidates)==1:
            rec = dict(candidates[0],selection='single_sample_member')
        else:
            rec = dict(evidence('unresolved','unknown'),issue='no_unique_sample_member')
        if not rec.get('facility'):
            facilities = {clean(m['listed_facility']) for m in candidates} - {''}
            beams = {clean(m['listed_beamline']) for m in candidates} - {''}
            facility = clean(meta.get('facility',''))
            if not facility and len(facilities)==1:
                facility = next(iter(facilities))
            if facility and not facility.upper().endswith('_XAFS'):
                rec.update(facility=facility,station_source='record_metadata',
                           beamline=clean(meta.get('beamline','')) or
                           (next(iter(beams)) if len(beams)==1 else ''))
        rec.update(upstream=members,has_upstream_channels=any(
            m['quality']=='detector_channels' and m['role']=='sample' for m in members))
        return rec

    def resolve(self, row, meta, loc, members):
        ds = row['dataset']
        if ds=='japan':
            uid = row['id'].partition(':')[2]
            return self.japan(uid,meta,members.pop(uid,[]))
        if ds=='bsrf' and loc.get('type')!='xdi':
            sid = row['id'].partition(':')[2]
            return self.read('.cache/bsrf_aligned_data/bsrf_'+sid+'.json',dict(spectra_id=sid))
        if loc.get('type') in {'xdi','specslab-xy'}:
            return self.read(loc['path'],meta,meta.get('xdi_sha256',''))
        if ds.startswith('experiment_'):
            path = meta.get('actual_source_path') or meta.get('source_path')
            if path:
                return self.read(path,meta,meta.get('actual_source_sha256') or meta.get('source_sha256'))
        raw = meta.get('raw_path') or meta.get('raw_member_path')
        if not raw and ds.startswith('external_mendeley_'):
            raw = 'raw/'+meta['source_file']
        if not raw:
            return dict(evidence('unresolved','unknown'),issue='no_upstream_locator')
        path = POOL/ds/raw
        sha = (meta.get('source_sha256') or meta.get('source_file_sha256')
               or meta.get('source_member_sha256') or meta.get('raw_sha256'))
        selector = {k:meta[k] for k in ('sheet_name','column_index','x_index','y_index',
                    'channel_name','record_index','spectrum_index','spot_id') if k in meta}
        tag = json.dumps(selector,sort_keys=True) if selector else ''
        r = self.read(path,dict(meta,technique=row['technique']),sha,tag)
        if not r.get('sha256'):
            return r
        if ds=='external_zenodo_hdf5_pool_v01':
            require(meta['record_id']=='14917057' and len(selector)==2,'I14 pixel identity')
            # The deposited description explicitly names the facility and beamline.
            relative = POOL/'external_assets_v01/zenodo_14917057/metadata.json'
            desc, fingerprint = digest_source(self.root,relative)
            require(b'I14' in desc and b'Diamond Light Source' in desc,'I14 source metadata')
            r.update(form='pixel',quality='image',channel='spectrum',facility='Diamond',
                     beamline='I14',station_source='deposit',metadata_sha256=fingerprint)
        elif ds=='external_figshare_iron_proteins_pool_v01':
            require(meta.get('signal_kind')=='literature_extracted_xanes','secondary source')
            r.update(form='literature',channel='spectrum',quality='secondary')
        elif ds.startswith('external_mendeley_'):
            require(meta.get('measurement_role')=='processed_native_xanes','processed source')
            r.update(form='column',channel='spectrum',quality='secondary')
        elif ds=='external_bco_dmo_pool_v01':
            require(meta.get('signal_kind')=='normalized_fluorescence','fluorescence spot')
            r.update(form='spot',channel='normalized',quality='secondary')
        elif ds=='external_zenodo_xanes_dat_pool_v01':
            r['form'] = 'spot'
        return r


def build(root):
    reader = Reader(root)
    members = reader.nims()
    dbfile = (root/'xas_atlas/.data/catalog.sqlite').resolve()
    db = sqlite3.connect(dbfile.as_uri()+'?mode=ro&immutable=1',uri=True)
    db.row_factory = sqlite3.Row
    db.execute('PRAGMA temp_store=MEMORY')
    try:
        pairs = {k:dict(material=m,confidence=c) for k,m,c in
                 db.execute('SELECT id,material,confidence FROM pairs')}
        links = defaultdict(list)
        for key, cid, path in db.execute('SELECT id,candidate,path FROM candidate_links ORDER BY id,candidate,path'):
            links[key].append(dict(id=cid,path=path))
        results = []
        for entry in db.execute(SQL):
            row = dict(entry)
            meta = json.loads(row.pop('detail'))
            loc = json.loads(row['locator'])
            key = row['id']
            alignment = meta.get('alignment',{})
            rec = reader.resolve(row,meta,loc,members)
            row.update(rec, locator=loc, pair=pairs.pop(key,None), links=links.pop(key,[]),
                       candidates=alignment.get('candidates') or [],
                       structure=alignment.get('confidence') or 'unassigned',
                       declared_signal=meta.get('signal_kind',''), unit_audit=meta.get('unit_audit',''),
                       source_record=meta.get('record_id',''), manifest=meta.get('manifest',''),
                       publication=meta.get('doi') or meta.get('source_url',''))
            results.append(row)
        require(not members and not pairs and not links,'unmatched evidence')
    finally:
        db.close()
    # Prefer the canonical collection as the representative of identical bytes.
    representatives = {}
    for r in sorted(results,key=lambda r: (r['dataset'] not in {'usa','canada','bsrf','japan'},r['id'])):
        r['exact_key'] = r['duplicate_of'] = None
        if key := record_key(r):
            r['exact_key'] = key[0]+(':'+key[1] if key[1] else '')
            r['duplicate_of'] = representatives.get(key)
            representatives.setdefault(key,r['id'])
        if r.get('facility')=='Aichi SR':
            r['facility']='AichiSR'
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--verify',type=Path)
    mode.add_argument('--atlas-root',type=Path)
    parser.add_argument('--index',type=Path,help='Local-only JSONL outside the repository')
    parser.add_argument('--output',type=Path)
    args = parser.parse_args()
    if args.verify:
        if args.output:
            parser.error('--verify is read-only')
        frozen = json.loads(args.verify.read_text(encoding='utf-8'))
        verify(frozen)
        if args.index:
            with args.index.open(encoding='utf-8') as stream:
                local = summarize([json.loads(line) for line in stream])
            require(frozen==local,'local index differs')
            print('Atlas private index matches public report')
        print('Atlas summary margins OK')
        return
    if args.index and args.index.resolve().is_relative_to(Path(__file__).resolve().parents[2]):
        parser.error('the local index must remain outside the repository')
    rows = build(args.atlas_root)
    report = summarize(rows)
    if args.index:
        args.index.parent.mkdir(parents=True,exist_ok=True)
        with args.index.open('w',encoding='utf-8') as stream:
            for row in rows:
                stream.write(json.dumps(row,ensure_ascii=False,sort_keys=True,allow_nan=False)+'\n')
    text = json.dumps(report,ensure_ascii=False,sort_keys=True,indent=2,allow_nan=False)+'\n'
    if args.output:
        args.output.write_text(text,encoding='utf-8')
    else:
        print(text,end='')


if __name__=='__main__':
    main()
