"""Read-only, streaming Atlas inventory. All derived locators remain in a private workspace."""
from pathlib import Path
from collections import defaultdict,Counter
from contextlib import closing
import re, argparse, gzip, hashlib, json, os, sqlite3, sys, zipfile
import numpy as np
import orjson
from ofp import require,dump,digest

def db(root,name):
    path=(root/'xas_atlas/.data'/(name+'.sqlite')).resolve()
    con=sqlite3.connect(path.as_uri()+'?mode=ro&immutable=1',uri=True)
    con.execute('PRAGMA query_only=ON')
    return closing(con)

def filehash(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()

def key(root):
    return {p.stem:filehash(p) for p in sorted((root/'xas_atlas/.data').glob('*.sqlite'))}

def fluorescence(path):
    text=path.read_text(errors='replace')
    labels=re.findall(r'(?im)^#\s*Column\.(\d+)\s*:\s*(\S+)',text)
    require(labels==[('1','energy'),('2','ifluor'),('3','i0')],'ambiguous channel')
    x,f,incident=np.loadtxt(path,usecols=(0,1,2)).T
    return x,np.divide(f,incident,where=incident>0,out=np.full_like(f,np.nan))

def inventory(root,work):
    require(root!=work and not (root/'xas_atlas').is_relative_to(work) and
            not work.is_relative_to(root/'xas_atlas'),'workspace must be separate from Atlas')
    work.mkdir(parents=True,exist_ok=True)
    os.environ['XAS_ATLAS_INDEX']=str(work/'cache')
    os.environ['XAS_ATLAS_ROOT']=str(root)
    sys.path.insert(0,str(root))
    from xas_atlas import curves
    from xas_atlas.catalog import FROZEN_EXPERIMENTS
    require(curves.DATA==work/'cache','refuse to write an external cache')
    fingerprints=set()
    counts=defaultdict(Counter)
    technical=defaultdict(Counter)
    sitecov=Counter()
    traces=defaultdict(lambda:[0,0,0.])
    roles=Counter()
    errors=Counter()
    hashes=key(root)
    journal=work/'inventory.jsonl.gz'
    def keep(source,kind,status,el,edge,technique,identifier,xx=None,yy=None,reason=''):
        n=0
        fp=None
        monotone=False
        if xx is not None:
            x=np.asarray(xx,dtype='<f8')
            y=np.asarray(yy,dtype='<f8')
            if x.shape==y.shape and x.ndim==1:
                good=np.isfinite(x)&np.isfinite(y)
                x=x[good];y=y[good];n=len(x)
                if n>=3:
                    monotone=bool(np.all(np.diff(x)>0))
                    h=hashlib.blake2b(x.tobytes(),digest_size=16)
                    h.update(y.tobytes())
                    fp=h.hexdigest()
        state='metadata' if status=='metadata' else 'missing' if not fp else 'review' if status=='review' else 'eels' if technique.upper()=='EELS' else 'curve'
        flags=counts[source]
        flags['rows']+=1
        flags[state]+=1
        flags['finite_points']+=n
        if fp:
            flags['read']+=1
            flags['nonascending']+=int(not monotone)
            flags['constant']+=int(y.max()==y.min())
            if source!='frozen':
                fingerprints.add(fp)
            else:flags['same']+=int(fp in fingerprints)
            if state=='curve':
                if source in ('catalog','mp'): technical[technique][kind]+=1
                group=traces[el+'|'+edge+'|'+kind] if source in ('catalog','mp') else [0,0,0]
                group[0]+=1;group[1]+=n;group[2]+=int(monotone)
        if reason:errors[reason]+=1
        f.write(orjson.dumps([source,identifier,el,edge,kind,technique,state,n,fp,monotone,reason])+b'\n')
    with gzip.open(journal.with_suffix('.part'),'wb',compresslevel=1) as f:
        with db(root,'catalog') as c:
            for role,total in c.execute('select role,sum(total) from datasets group by role'):
                roles[role]=total
            view={t:c.execute('select count(*) from '+t).fetchone()[0] for t in ['datasets','candidate_links','pair_views','variants','pairs','spectra']}
            for i,(identifier,kind,status,el,edge,technique,locator) in enumerate(c.execute('select id,kind,status,absorber,edge,technique,locator from spectra')):
                args=('catalog',kind,status,el,edge,technique,identifier)
                if status=='metadata':
                    keep(*args);continue
                try:
                    loc=orjson.loads(locator)
                    curve=curves.load(loc)
                    keep(*args,curve.energy,curve.signal)
                except (ValueError,OSError,KeyError,IndexError,TypeError) as exc:
                    if isinstance(exc,ValueError) and loc.get('type')=='xdi':
                        try:
                            x,y=fluorescence(root/loc['path'])
                            keep(*args,x,y)
                            counts['catalog']['fluorescenceProxy']+=1
                            continue
                        except (ValueError,OSError):
                            pass
                    why=type(exc).__name__
                    if errors[why]==0: print('Read issue',identifier,repr(exc)[:200],flush=True)
                    keep(*args,reason=why)
                if (i+1)%100000==0:print('catalog',i+1,flush=True)
            counts['variants']['sameLocator']=0
            for ident,name,loc,primary,kind,status,el,edge,tech in c.execute("""select v.id,v.name,v.locator,
                s.locator,s.kind,s.status,s.absorber,s.edge,s.technique from variants v left join spectra s on s.id=v.id"""):
                require(primary is not None,'variant without owner')
                if primary==loc:
                    counts['variants']['sameLocator']+=1
                    continue
                try:
                    v=curves.load(orjson.loads(loc))
                    keep('variants',kind,status,el,edge,tech,ident+'|'+name,v.energy,v.signal)
                except (OSError,ValueError,KeyError,IndexError,TypeError) as exc:
                    keep('variants',kind,status,el,edge,tech,ident+'|'+name,reason=type(exc).__name__)
            require(counts['variants']['rows']+counts['variants']['sameLocator']==view['variants'],'variants incomplete')
            view['candidateOwners']=c.execute('select count(distinct id) from candidate_links').fetchone()[0]
            view['distinctCandidates']=c.execute('select count(distinct candidate) from candidate_links').fetchone()[0]
            view['distinctViewIds']=c.execute('select count(distinct record_id) from pair_views').fetchone()[0]
            view['viewGroups']=dict(c.execute('select view,count(*) from pair_views group by view'))
        require(counts['catalog']['rows']==view['spectra'],'catalog incomplete')
        with db(root,'mp') as c,zipfile.ZipFile(root/'mp-xas.zip') as archive:
            aliases=set(c.execute('select member,line from archive_aliases'))
            members=list(c.execute('select member,lines,crc,duplicates,invalid from archive_members order by member'))
            mp_total=c.execute('select count(*) from spectra').fetchone()[0]
            mpids={r[0] for r in c.execute('select id from spectra')}
            for idx,(member,size,crc,duplicates,invalid) in enumerate(members):
                require(archive.getinfo(member).CRC==crc and invalid==0,'archive revision differs')
                skipped=0
                with gzip.GzipFile(fileobj=archive.open(member)) as inp:
                    for i,line in enumerate(inp):
                        if (member,i) in aliases:
                            skipped+=1
                            continue
                        row=orjson.loads(line)
                        s=row.get('spectrum') or {}
                        ident='mp:'+row['spectrum_id']
                        mpids.remove(ident)
                        keep('mp','simulation','curve',row.get('absorbing_element') or '',row.get('edge') or '',
                             row.get('spectrum_type') or 'XAS',ident,s.get('x'),s.get('y'))
                require(size==i+1 and skipped==duplicates,'archive member discrepancy')
                if idx%50==0:print('MP',idx+1,flush=True)
            require(not mpids and counts['mp']['rows']==mp_total,'archive incomplete')
        with np.load(root/FROZEN_EXPERIMENTS,allow_pickle=False) as pool:
            x=pool['energy_relative_ev']
            data=pool['experiment']
            mask=pool['valid_mask']
            elements,edges=pool['absorber'].astype(str),pool['edge'].astype(str)
            for j,y in enumerate(data):
                keep('frozen','experiment','curve',str(elements[j]),str(edges[j]),'XAS',str(j),
                     x if x.ndim==1 else x[j],np.where(mask[j],y,np.nan))
    journal.with_suffix('.part').replace(journal)
    with db(root,'physics') as c:
        integrals=[]
        for symbol,raw in c.execute('select symbol,data from atoms'):
            atom=orjson.loads(raw)
            err=abs(float(np.trapezoid(atom['density'],atom['r']))-atom['z'])/atom['z']
            integrals.append(err)
            sitecov['subshells']+=len(atom['orbitals'])
        for material,el,raw in c.execute('select * from sites'):
            data=orjson.loads(raw)
            sitecov['geometries']+=1
            sitecov['withDistance']+=int(bool(data.get('mean_first_shell_distance')))
    summary=dict(indices=hashes,counts=counts,unique=len(fingerprints),readIssues=errors,views=view,byRole=roles,
                 aliasMP=len(aliases),members=len(members),byTechnique=technical,atoms=len(integrals),
                 maxRadialElectronError=max(integrals),**sitecov)
    (work/'support.json').write_text(dump(traces))
    summary.update(script=filehash(Path(__file__)),journal=filehash(journal),support=filehash(work/'support.json'))
    (work/'coverage.json').write_text(dump(summary))
    print(dump(summary))
    return summary

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--atlas',type=Path,required=True)
    parser.add_argument('--workspace',type=Path,required=True)
    opts=parser.parse_args()
    inventory(opts.atlas.resolve(),opts.workspace.resolve())
