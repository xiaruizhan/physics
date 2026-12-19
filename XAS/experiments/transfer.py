"""Predefined positive and open-set controls across beamlines. Development only."""
import argparse
from pathlib import Path
import json
from hashlib import sha256
from src.candidates import compare, leaders, signal
from experiments.candidates_check import load_records, parse_xdi, safe


def panel(queries,bank):
    if bank.keys() & queries.keys():
        raise ValueError('overlap with reference scans')
    labels={k:v[0] for k,v in bank.items()}
    rows={}
    for key,(known,x,y) in queries.items():
        result=compare(x,y,{k:v[1:] for k,v in bank.items()})
        best=result['first']
        match=(len(best)==1 and labels[best[0]]==known) if known in labels.values() else None
        rows[key]=dict(label=known, matched=match, **result)
    return dict(references=labels,queries=rows,eligible=sum(r['matched'] is not None for r in rows.values()),
                matches=sum(r['matched'] is True for r in rows.values()))


def check_panel(d):
    labels=d['references']
    eligible=matches=0
    for key,r in d['queries'].items():
        first=leaders(r['cosine'])
        match=None
        if r['label'] in labels.values():
            eligible+=1
            match=len(first)==1 and labels[first[0]]==r['label']
            matches+=int(match)
        if (key in labels or labels.keys()!=r['cosine'].keys() or first!=r['first'] or
                not all(-1<=s<=1 for s in r['cosine'].values()) or r['matched'] is not match or
                r['assignment'] is not None or len(r['omissions'])!=6 or
                any(not k or not set(k)<=labels.keys() for k in r['omissions'])):
            raise ValueError('inconsistent transfer control')
    if (eligible,matches)!=(d['eligible'],d['matches']):
        raise ValueError('incorrect denominators')


def verify(out,screen):
    bmm={k for k,r in screen['rows'].items() if r['facility']=='NSLS-II'}
    cls=screen['rows'].keys()-bmm
    if set(out)!= {'to_CLS','from_CLS_1','from_CLS_2'}:
        raise ValueError('unexpected comparison')
    for name,d in out.items():
        check_panel(d)
        if name=='to_CLS':
            required=bmm
            queries=cls
        else:
            required=cls
            queries=bmm
        refs=d['references']
        if (not refs.keys()<=required or len(refs)!=(3 if name=='to_CLS' else 2)
                or d['queries'].keys()!=queries or
                any(screen['rows'][k]['label']!=label for k,label in refs.items()) or
                any(screen['rows'][k]['label']!=r['label'] for k,r in d['queries'].items())):
            raise ValueError('unexpected cross-site references')
    if out['from_CLS_1']['references'].keys() | out['from_CLS_2']['references'].keys()!=cls:
        raise ValueError('scan partition changed')


def experimental_bank(root,index,screen):
    groups={'NSLS-II':{},'scan1':{},'scan2':{}}
    for r in load_records(index):
        key=r['id']
        if key not in screen['rows']:
            continue
        raw=safe(root,r['path']).read_bytes()
        mode=screen['rows'][key]['mode']
        if sha256(raw).hexdigest()!=screen['rows'][key]['original_sha256']:
            raise ValueError('changed scan')
        h,t=parse_xdi(raw,['energy','mu','i0','itrans' if mode=='transmission' else 'ifluor','irefer'])
        group='NSLS-II' if mode=='transmission' else h['Scan.number']
        groups[group][key]=(h['Sample.name'],t[:,0],signal(mode,t[:,2],t[:,3]))
    return groups


def compute(root,index,screen):
    g=experimental_bank(root,index,screen)
    bmm=g['NSLS-II']
    result={'to_CLS':panel(g['scan1']|g['scan2'],bmm),
            'from_CLS_1':panel(bmm,g['scan1']),'from_CLS_2':panel(bmm,g['scan2'])}
    verify(result,screen)
    return result


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--atlas-root',type=Path,required=True)
    parser.add_argument('--index',type=Path,required=True)
    args=parser.parse_args()
    screen=json.loads((Path(__file__).parents[1]/'results/candidates.json').read_text())
    print(json.dumps(compute(args.atlas_root,args.index,screen),sort_keys=True,indent=2,allow_nan=False))
