"""Validate the FEFF software map without FEFF or NumPy.

Run 'python3 -B tools/software.py --stage fms' for an inspectable single process.
With a local licensed archive, --archive checks each pinned definition and call
site against the unmodified Fortran distribution, without extracting it.
--traces accepts the isolated process logs from the existing FEFF replay.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
import math
from pathlib import Path
import re
from statistics import median
import zipfile

ROOT = Path(__file__).resolve().parents[1]
MODULES = 'rdinp atomic pot screen opconsat xsph fms mkgtr path genfmt ff2x sfconv'.split()
INACTIVE = {'screen', 'opconsat', 'sfconv'}
EMPTY = {'path', 'genfmt'}
ROUTES = {'pot': 'potential', 'xsph': 'hole', 'fms': 'response'}
# These are the cost attribution groups used in the component leaderboard.
ATTRIBUTION = {
    'geometry': {'rdinp'},
    'potential': {'atomic','pot','screen','opconsat'},
    'hole': {'xsph'},
    'response': {'fms'},
    'spectrum': {'mkgtr','path','genfmt','ff2x','sfconv'},
}
HOST_FILES = {
    'engine/compile.py', 'engine/run.py', 'engine/embedding.cpp',
    'engine/test_schur.py', 'engine/mixing.cpp', 'tools/scf_branch.py',
}


def check(ok, message):
    if not ok:
        raise ValueError('software map: '+message)


def valid_hash(value):
    return isinstance(value,str) and bool(re.fullmatch('[0-9a-f]{64}',value))


def read(path):
    def unique(pairs):
        fields=dict(pairs)
        check(len(fields)==len(pairs), 'duplicate field')
        return fields
    return json.loads(path.read_text(encoding='utf-8'),object_pairs_hook=unique)


def indexed(rows, key='id'):
    result={r[key]:r for r in rows}
    check(len(result)==len(rows) and bool(rows), 'empty or duplicate '+key)
    return result


def text(item, *keys):
    for key in keys:
        value=item.get(key)
        check(isinstance(value,str) and 0<len(value.strip())<=600 and
              not re.search(r'[<>]|/Users/|/home/|file:|\\|\.xdi\b|\.sqlite|canada:',value,re.I),
              'invalid text '+key)


def location(item, sources):
    src=sources.get(item.get('file'))
    line=item.get('line')
    check(src and type(line) is int and 1<=line<=src['lines'],'invalid source location')


def verify_sources(graph, archive=None, root=ROOT):
    """Compare only names, line positions and checksums. No source is exported."""
    sources=indexed(graph['sources'],'file')
    content={}
    def read_source(record,raw):
        lines=raw.decode('latin-1').splitlines()
        check(sha256(raw).hexdigest()==record['sha256'] and len(lines)==record['lines'],
              'different source revision '+record['file'])
        content[record['file']]=lines
    for record in sources.values():
        path=record['file']
        check(type(record['lines']) is int and 0<record['lines']<=1_000_000 and valid_hash(record['sha256']),
              'source metadata')
        if path in HOST_FILES:
            read_source(record,(root/path).read_bytes())
        else:
            check(re.fullmatch(r'[A-Z0-9_]+/[\w-]+\.f90',path),'unknown source path')
    check(HOST_FILES<=sources.keys(), 'missing platform implementation')
    if archive is not None:
        with zipfile.ZipFile(archive) as dist:
            members=set(dist.namelist())
            for rec in sources.values():
                if rec['file'] in HOST_FILES:
                    continue
                member='feff10/src/'+rec['file']
                check(member in members and dist.getinfo(member).file_size<=50_000_000,
                      'missing or invalid source '+member)
                read_source(rec,dist.read(member))
        for obj in graph['artifacts']:
            declared=obj['name'].split('（')[0]
            line=content[obj['file']][obj['line']-1].split('!')[0]
            check(declared in line, 'artifact location mismatch '+declared)
    for stage in graph['stages']:
        for point in stage['evidence']:
            if point['file'] in content:
                line=content[point['file']][point['line']-1]
                check(line.strip() and not line.lstrip().startswith(('!', '#', '//')),
                      'evidence points to a comment or an empty line')
        calls=indexed(stage['calls'])
        for item in calls.values():
            location(item,sources)
            f=item['file']
            if f not in content:
                continue
            symbol=re.escape(item['name'])
            decl=content[f][item['line']-1].split('!')[0]
            check(re.search(r'^\s*(?:(?:recursive|pure|elemental|module)\s+)?(?:program|subroutine)\s+'+
                            symbol+r'\b',decl,re.I), 'definition mismatch '+item['name'])
            if item['parent']:
                parent=calls[item['parent']]
                start=parent['line']-1
                stop=item['via']-1
                body=content[parent['file']]
                check(not any(re.match(r'^\s*end\s*(?:subroutine|program)\b',s,re.I)
                              for s in body[start+1:stop]),'outside caller')
                check(re.search(r'\bcall\s+'+symbol+r'\b',body[stop].split('!')[0],re.I),
                      'call site mismatch '+item['name'])
        for impl in stage['implementations']:
            source=impl['source']
            if source in content:
                check(impl['entry'].lower() in content[source][impl['line']-1].lower(),
                      'implementation entry mismatch')
    return len(content)


def replay_log(raw):
    """Derive safe facts from one historical per-module trace, never from new jobs."""
    parts=re.split(r'^=== ([a-z0-9]+) ===\s*$',raw.decode(errors='replace'),flags=re.M)
    check(parts[1::2]==MODULES,'module order')
    logs=dict(zip(parts[1::2],parts[2::2]))
    check({k for k,v in logs.items() if not v.strip()}==INACTIVE,'unrecognised enabled modules')
    check('FEFF 10.0.0' in logs['rdinp'],'wrong FEFF version')
    def number(stage,pattern):
        m=re.search(pattern,logs[stage])
        check(m,'missing evidence '+stage)
        return int(m[1])
    flags={k:sorted(set(re.findall(r'IEEE_[A-Z_]+',v))) for k,v in logs.items() if 'IEEE_' in v}
    sizes=re.findall(r'OFP_SCHUR\s+(\d+)\s+(\d+)',logs['fms'])
    check(len(set(sizes))<=1,'variable dimensions')
    scf=re.search(r'Convergence reached in\s+(\d+)',logs['pot'])
    return dict(log=sha256(raw).hexdigest(),flags=flags,
                paths=number('path',r'(\d+) paths retained'),
                atoms=number('fms',r'FMS for a cluster of\s+(\d+) atoms'),
                energies=number('fms',r'Using\s+(\d+) energy points'),
                iterations=int(scf[1]) if scf else 0,updates=logs['pot'].count('Charge distance='),
                restarts=max(len(re.findall(r'SCF ITERATION NUMBER\s+1\b',logs['pot']))-1,0),
                solves=len(sizes),
                dimensions=list(map(int,sizes[0])) if sizes else [])


def verify_traces(graph, data, traces=None):
    """A replay is a separate observation, never a fourth timed trial."""
    expected={(m['id'],k):(m,row['trials'][0]) for m in data['models'] for k,row in m['systems'].items()}
    seen=set()
    for trace in graph['traces']:
        token=trace['model'],trace['system']
        check(token in expected and token not in seen,'missing or duplicated trace target')
        seen.add(token)
        m,trial=expected[token]
        check(trace['xmu']==trial['xmu'] and valid_hash(trace['log']),'trace does not match scored spectrum')
        check(set(trace['flags'])<=set(MODULES)-INACTIVE and
              all(flags and all(re.fullmatch('IEEE_[A-Z_]+',s) for s in flags) for flags in trace['flags'].values()),
              'invalid process flags')
        check(all(type(trace[k]) is int and trace[k]>=0 for k in ('paths','atoms','energies','iterations','updates','restarts','solves')),
              'invalid replay count')
        check(trace['paths']==0 and trace['atoms']>0 and trace['energies']>0,'changed path or FMS evidence')
        check(trace['updates']==len(trial['scf']) and trace['iterations']+trace['restarts']==trace['updates'],
              'SCF trace mismatch')
        if m['components']['response']=='schur':
            shape=trace['dimensions']
            check(trace['solves']==trace['energies'] and len(shape)==2 and
                  all(type(x) is int for x in shape) and 0<shape[1]<shape[0],'missing absorber solves')
        else:
            check(not trace['solves'] and not trace['dimensions'],'unexpected C++ invocation')
        if traces:
            path=traces/(m['variant']+'-'+trace['system']+'.txt')
            check(replay_log(path.read_bytes())=={k:v for k,v in trace.items() if k not in ('model','system','xmu')},
                  'replay log differs')
    check(seen==expected.keys(),'incomplete replay coverage')


def validate(graph,data,root=ROOT):
    serialized=json.dumps(graph,allow_nan=False,ensure_ascii=False)
    check(not re.search(r'(/Users/|/home/|file://|\.sqlite|\.xdi\b|canada:|record_dir|[A-Z]:\\\\|<script)',serialized,re.I),
          'private location or embedded data')
    check(graph['id']=='feff10' and graph['version']=='10.0.0','unknown engine')
    check(graph['cohort']==data['models'][0]['cohort'] and graph['protocol']==data['reference']['version'],
          'wrong reference revision')
    check(graph['languages']==['Fortran 90','C++17','Python'],'language contract')
    text(graph,'name','scope','summary','runtime')
    for note in graph['notes']:
        text({'note':note},'note')
    stages=indexed(graph['stages'])
    check(list(stages)==MODULES, 'the process schedule is versioned')
    artifacts=indexed(graph['artifacts'])
    sources=indexed(graph['sources'],'file')
    runner=read(root/'reference/runner.json')
    for filename,signature in runner['sources'].items():
        check(sources['engine/'+filename]['sha256']==signature,'different pinned host source')
    for link in graph['links']:
        text(link,'name','url')
        check(link['url'].startswith(('https://times-software.github.io/feff10/','https://arxiv.org/abs/')),
              'external reference')
    producers={'deck':None}
    expected=set()
    for key,obj in artifacts.items():
        text(obj,'name','description','units','kind','shape')
        check(re.fullmatch('[a-z][a-z0-9-]*',key),'invalid artifact id')
        check(obj['kind'] in ('control','geometry','state','response','observation','diagnostic'),'unknown file kind')
        location(obj,sources)
    for sid,stage in stages.items():
        text(stage,'name','phase','language','summary','physics','equation','condition','entry','scope')
        state='disabled' if sid in INACTIVE else 'empty' if sid in EMPTY else 'active'
        check(stage['state']==state,'wrong active branch')
        check(stage['component'] in data['models'][0]['components']
              and sid in ATTRIBUTION.get(stage['component'],set()),'unregistered architecture layer')
        for kind in ('inputs','outputs'):
            ports=stage[kind]
            check(ports and len(set(ports))==len(ports) and set(ports)<=artifacts.keys(),'bad '+kind)
        for port in stage['inputs']:
            check(port in producers,'cyclic or missing producer')
            if producers[port]:
                expected.add((producers[port],sid,port))
        for port in stage['outputs']:
            check(port not in producers,'duplicate producer')
            producers[port]=sid
        calls=indexed(stage['calls'])
        check(len(calls)>=4,'incomplete function coverage')
        for i,call in enumerate(calls.values()):
            text(call,'name','role')
            if call['id']=='gglu' and sid=='fms':
                check(call['file']=='FMS/gglu.f90','incorrect solver boundary')
            check(call['id']==call['name'].lower() and re.fullmatch('[a-z0-9_]+',call['id']),'routine id')
            location(call,sources)
            if i==0:
                check(call['parent'] is None and call['via'] is None and call['name']==stage['entry']
                      and call['file']==stage['source'],'incorrect program entry')
            else:
                parent=call['parent']
                check(parent in list(calls)[:i], 'invalid caller or cycle')
                location(dict(file=calls[parent]['file'],line=call['via']),sources)
                check(call['via']>calls[parent]['line'],'call before definition')
        check(stage['replace'] and len(stage['checks'])>=2 and len(stage['metrics'])>=2,'missing review criteria')
        check(stage['evidence'] and all(isinstance(v,str) and v.strip() for v in stage['metrics']),
              'missing source or metric')
        if 'loop' in stage:
            loop=stage['loop']
            text(loop,'state','stop')
            check(loop['feedback'] and set(loop['feedback'])<=calls.keys(),'unknown feedback step')
        for item in stage['replace']:
            text(item,'target','idea','language')
            check(item['target'].lower() in calls,'unknown replacement site')
        for item in stage['checks']:
            text(item,'name','criterion')
        for point in stage['evidence']:
            text(point,'role')
            location(point,sources)
        impls=indexed(stage['implementations'])
        mapping=ROUTES.get(sid)
        routes={m['components'][mapping] if mapping else sid for m in data['models']}
        check(routes==impls.keys(),'implementation coverage')
        for iid,impl in impls.items():
            text(impl,'name','language','entry','summary','check')
            if iid!='schur':
                decl=calls.get(impl['entry'].lower())
                check(decl and (decl['file'],decl['line'])==(impl['source'],impl['line']),
                      'implementation points outside the indexed call tree')
            location(dict(file=impl['source'],line=impl['line']),sources)
            required=[m['id'] for m in data['models'] if not mapping or m['components'][mapping]==iid]
            check(impl['models']==sorted(required),'wrong implementation assignment')
            binary=(iid+'/fms') if sid=='fms' else 'blas/pot' if sid=='pot' else 'Seq/'+sid
            check(impl['binary']==binary and impl['sha256']==runner['binaries'][binary],'binary mismatch')
            if iid=='schur':
                interface=impl.get('interface',{})
                text(interface,'caller','bridge','link','guard','failure','layout','test','limitations')
                check(interface['caller']==calls['gglu']['file'] and interface['bridge']=='engine/compile.py'
                      and interface['test']=='engine/test_schur.py' and impl['entry']=='ofp_schur_',
                      'missing C++ bridge')
                location(dict(file=interface['bridge'],line=interface['line']),sources)
                check(len(interface['steps'])==3 and interface['inputs'] and interface['outputs'],
                      'incomplete C++ contract')
                for port in interface['inputs']+interface['outputs']:
                    text({'port':port},'port')
                for step in interface['steps']:
                    text(step,'name','equation')
                    location(dict(file=impl['source'],line=step['line']),sources)
    check(artifacts.keys()==producers.keys(),'orphan artifact')
    edges=graph['edges']
    actual={(e['from'],e['to'],e['artifact']) for e in edges}
    check(len(actual)==len(edges) and actual==expected,'inconsistent data flow')
    for edge in edges:
        src,dest,key=edge['from'],edge['to'],edge['artifact']
        branch='data'
        if artifacts[key]['kind']=='control':
            branch='auxiliary'
        if src in INACTIVE or dest in INACTIVE or key=='poles':
            branch='conditional'
        elif src in EMPTY or dest in EMPTY:
            branch='paths'
        check(branch==edge['branch'],'wrong branch semantics')
    verify_sources(graph,root=root)
    verify_traces(graph,data)
    return graph


def costs(sid,model):
    repeats=model['systems']
    totals={}
    for target in [*repeats,'all']:
        systems=list(repeats.values()) if target=='all' else [repeats[target]]
        runs=[sum(s['trials'][i]['stages'][sid] for s in systems) for i in range(3)]
        wall=[sum(s['trials'][i]['wall'] for s in systems) for i in range(3)]
        check(all(0<t<=w and math.isfinite(w) for t,w in zip(runs,wall)), 'invalid trial cost')
        totals[target]=dict(seconds=median(runs),runs=runs,
                            share=median(t/w for t,w in zip(runs,wall)))
    return totals


def impact(graph,sid):
    """Conservative process replay for changed outputs, including active empty path files.

    This is not a source rebuild plan. A library routine linked into multiple
    processes may require rebuilding each of them. Use --routine to find them.
    """
    direct=set()
    live={sid}
    possible={sid}
    stages=indexed(graph['stages'])
    for target in stages:
        for edge in graph['edges']:
            if edge['to']!=target:
                continue
            src=edge['from']
            if src in possible:
                possible.add(target)
            if src in live and edge['branch']!='conditional':
                live.add(target)
                if src==sid:
                    direct.add(target)
    return dict(direct=[s for s in stages if s in direct],
                downstream=[s for s in stages if s!=sid and s in live],
                conditional=[s for s in stages if s in possible-live])


def match_kernels(models,timing):
    """Match final scatterers only, keeping the rest of each registered run fixed."""
    def group(m):
        return (m['architecture'],m['protocol'],m['cohort'],m['machine'],
                tuple(sorted((k,v) for k,v in m['components'].items() if k!='response')))
    controls=[m for m in models if m['components']['response']=='blas']
    rows=[]
    for m in models:
        paired=[v for v in controls if group(v)==group(m)]
        check(len(paired)==1,'no unique solver control')
        base=paired[0]
        for target in [*m['systems'],'all']:
            systems=list(m['systems']) if target=='all' else [target]
            deviation=max(abs(x-y) for k in systems for x,y in
                          zip(m['systems'][k]['mu'],base['systems'][k]['mu'],strict=True))
            a=timing[m['id']][target]
            b=timing[base['id']][target]
            ratios=[u/v for u,v in zip(b['runs'],a['runs'],strict=True)]
            full_runs=lambda model:[sum(model['systems'][k]['trials'][i]['wall'] for k in systems)
                                    for i in range(3)]
            wall_ratios=[u/v for u,v in zip(full_runs(base),full_runs(m),strict=True)]
            rows.append(dict(model=m['id'],baseline=base['id'],system=target,
                             seconds=a['seconds'],ratio=median(ratios),range=[min(ratios),max(ratios)],
                             ratios=ratios,wallRatios=wall_ratios,wallRatio=median(wall_ratios),
                             spectrumMax=deviation,withinTolerance=deviation<=2e-5,
                             fasterTrials=sum(r>1 for r in ratios)))
    return rows


def find_routine(graph,symbol):
    """All indexed call contexts, including dormant branches and C++ implementations."""
    matches=[]
    for stage in graph['stages']:
        calls=indexed(stage['calls'])
        name=symbol.lower()
        if name not in calls:
            for impl in stage['implementations']:
                if impl['entry'].lower()==name:
                    matches.append(dict(stage=stage['id'],state=stage['state'],implementation=impl))
            continue
        chain=[]
        while name:
            node=calls[name]
            chain.append(node)
            name=node['parent']
        matches.append(dict(stage=stage['id'],state=stage['state'],chain=chain[::-1]))
    return matches


def load_software(root,data):
    graph=validate(read(root/'catalog/software.json'),data,root)
    for stage in graph['stages']:
        sid=stage['id']
        stage['impact']=impact(graph,sid)
        stage['timing']={m['id']:costs(sid,m) for m in data['models']}
        if sid=='fms':
            stage['comparisons']=match_kernels(data['models'],stage['timing'])
            stage['comparisonRule']='按相同架构、硬件、势和芯空穴匹配加速 LU。同轮对照进程秒数除以候选进程秒数，三轮取中位。范围为实测极值。谱差按完整归一谱逐点比较。'
        counts=Counter(s for row in graph['traces'] for s in row['flags'].get(sid,[]))
        stage['warnings']=dict(counts)
    graph['counts']=dict(processes=len(graph['stages']),artifacts=len(graph['artifacts']),
                         files=len(graph['sources']),edges=len(graph['edges']),
                         calls=sum(len(s['calls']) for s in graph['stages']),
                         routines=len({(v['file'],v['line']) for s in graph['stages'] for v in s['calls']}),
                         replays=len(graph['traces']))
    return graph


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive',type=Path)
    parser.add_argument('--traces',type=Path)
    view=parser.add_mutually_exclusive_group()
    view.add_argument('--stage',choices=MODULES)
    view.add_argument('--routine',help='Trace a routine across recorded process entry points')
    opts=parser.parse_args()
    from build import compile_data
    data=compile_data()
    graph=load_software(ROOT,data)
    result=dict(graph['counts'])
    if opts.archive:
        result['verifiedSources']=verify_sources(graph,opts.archive)
    if opts.traces:
        verify_traces(graph,data,opts.traces)
        result['verifiedTraces']=len(graph['traces'])
    if opts.stage:
        stage=indexed(graph['stages'])[opts.stage]
        result['stage']=stage
        result['artifacts']=[r for r in graph['artifacts'] if r['id'] in stage['inputs']+stage['outputs']]
        result['edges']=[r for r in graph['edges'] if opts.stage in (r['from'],r['to'])]
    if opts.routine:
        result['contexts']=find_routine(graph,opts.routine)
        check(result['contexts'],'routine is not indexed')
    print(json.dumps(result,ensure_ascii=False,indent=2,allow_nan=False))


if __name__=='__main__':
    main()
