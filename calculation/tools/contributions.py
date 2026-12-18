"""Compile declarative scientific contributions for the static site. Never import submitted code."""
import argparse
from copy import deepcopy
import hashlib
import io
import itertools
import json
import math
from pathlib import Path, PurePosixPath
import re
from statistics import mean, median
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parents[1]
STORE = ROOT/'contributions'
VERSION = 'ofp-contribution/1'
KINDS = 'system observable method architecture component task implementation result review'.split()
ROLES = 'theory implementation experiment evaluation maintainer reproduction reviewer'.split()
REVIEW_ROLES = 'code physics mathematics experiment performance reproduction'.split()
MAX_FILE = 2_000_000
MAX_PACKAGE = 12_000_000
MAX_FILES = 128


def require(ok,reason):
    if not ok:
        raise ValueError(reason)


def keys(obj,names):
    expected=set(names.split())
    require(type(obj) is dict and set(obj)==expected,'字段不匹配，应提供 '+names)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def encode(data):
    return json.dumps(data,sort_keys=True,allow_nan=False,separators=(',',':'),ensure_ascii=False).encode()


def digest(obj):
    return sha(encode(obj))


def parse(data):
    def pairs(values):
        out=dict(values)
        require(len(out)==len(values),'拒绝重复 JSON 键。')
        return out
    def invalid(value):
        raise ValueError('拒绝非有限 JSON 值 '+value)
    obj=json.loads(data,object_pairs_hook=pairs,parse_constant=invalid)
    encode(obj)
    return obj


def clean(text,limit=250):
    return (isinstance(text,str) and 0<len(text)<=limit and text.strip()==text and text.isprintable()
            and not re.search(r'[<>]|(?:/Users/|/home/|file://|[a-zA-Z]:\\)',text))


def slug(key):
    return type(key) is str and bool(re.fullmatch('[a-z0-9][a-z0-9-]{0,62}',key))


def person(key):
    return type(key) is str and bool(re.fullmatch('[a-zA-Z0-9][a-zA-Z0-9_-]{0,62}',key))


def pin(key):
    return type(key) is str and bool(re.fullmatch('[a-f0-9]{64}',key))


def finite(x):
    return type(x) in (int,float) and math.isfinite(x) and abs(x)<=1e100


def relative(path):
    require(clean(path,300) and re.fullmatch('[A-Za-z0-9._/-]+',path) and
            all(part and not part.startswith('.') for part in path.split('/')), '仅接受无隐藏段的相对文件名。')
    return PurePosixPath(path)


def ref(item):
    """Both the versioned manifest and each named blob are pinned."""
    return dict(id=item['id'],sha256=digest(item))


def public_file(path):
    """Only existing public project blobs may be referenced outside an entry's own tree."""
    reviewed=parse((ROOT/'reference/reviewed.json').read_bytes())['files']
    if path in reviewed:
        allowed=reviewed[path]
    elif path in ('engine/FEFF-LICENSE','engine/inputs/FeO/base.inp','engine/inputs/Pd/base.inp'):
        allowed=None
    elif re.fullmatch(r'branching/records/branch-[0-9a-f]{20}\.json',path):
        allowed=None
    else:
        raise ValueError('不能引用目录外的私有文件。')
    src=ROOT/path
    require(src.is_file() and not src.is_symlink() and src.resolve().is_relative_to(ROOT)
            and src.stat().st_size<=MAX_FILE,'公开文件不可用。')
    data=src.read_bytes()
    require(allowed is None or sha(data)==allowed,'固定数据摘要不一致。')
    return data


def payload_path(key,name):
    path=relative(name)
    return len(path.parts)>=4 and path.parts[:2]==('contributions',key) and path.parts[2] in ('src','evidence','reference')


def load_tree(path):
    """Read a single directory without following symlinks or executing build instructions."""
    path=Path(path)
    require(path.is_dir() and slug(path.name) and not path.is_symlink(), '贡献必须位于独立的命名目录。')
    data={}
    size=0
    for file in sorted(path.rglob('*')):
        require(not file.is_symlink(), '不接收符号链接。')
        if file.is_dir():
            continue
        require(file.is_file() and 0<file.stat().st_size<=MAX_FILE and len(data)<MAX_FILES, '文件过大、空文件或文件数超限。')
        size+=file.stat().st_size
        require(size<=MAX_PACKAGE,'投稿包过大。')
        name='contributions/'+path.name+'/'+file.relative_to(path).as_posix()
        relative(name)
        data[name]=file.read_bytes()
    return data


def load_zip(path):
    """Validate in memory. Packages never touch the working tree."""
    data={}
    size=0
    with zipfile.ZipFile(path) as z:
        for entry in z.infolist():
            name=entry.filename
            parts=relative(name).parts
            require(len(parts)>=3 and parts[0]=='contributions' and slug(parts[1]),'归档路径错误。')
            require(name not in data and not entry.is_dir() and len(data)<MAX_FILES and
                    0<entry.file_size<=MAX_FILE and not entry.flag_bits&1 and
                    (entry.external_attr>>16)&0o170000 in (0,0o100000),'不能使用链接、重复、加密、空或超限文件。')
            size+=entry.file_size
            require(size<=MAX_PACKAGE,'归档展开后过大。')
            data[name]=z.read(entry)
    require(data,'不能提交空的归档。')
    return data


def as_list(value):
    return list(value) if isinstance(value,(list,tuple)) else [value]


def changeset(addition):
    """Collect one PR before resolving any references, across directories and ZIP archives."""
    changes={}
    seen_paths=set()
    size=0
    for path in as_list(addition):
        path=Path(path)
        require(not path.is_symlink(),'拒绝符号链接。')
        files=load_tree(path) if path.is_dir() else load_zip(path)
        require(files,'投稿目录为空。')
        batch={}
        for name,content in files.items():
            key=relative(name).parts[1]
            require(key not in changes,'变更集中重复提交了同一条目 '+key)
            require(name.casefold() not in seen_paths,'文件路径重复或大小写冲突。')
            seen_paths.add(name.casefold())
            size+=len(content)
            require(size<=MAX_PACKAGE and len(seen_paths)<=MAX_FILES,'整批投稿总大小或文件数超限。')
            batch.setdefault(key,{})[name]=content
        changes.update(batch)
    require(changes,'未选中投稿。')
    return changes


def load_blob(key,descriptor,files):
    name=descriptor['path']
    if payload_path(key,name):
        require(name in files,'贡献缺少文件 '+name)
        data=files[name]
    else:
        data=public_file(name)
    require(pin(descriptor['sha256']) and sha(data)==descriptor['sha256'],'内容与登记摘要不匹配 '+name)
    return data


def ports(items):
    require(type(items) is list and len(items)<=64,'接口必须是端口数组。')
    for item in items:
        keys(item,'quantity unit shape')
        require(all(clean(v,100) for v in item.values()),'每个端口需注明物理量、单位和形状。')
    names=[item['quantity'] for item in items]
    require(len(set(names))==len(names),'端口物理量重名。')
    return {item['quantity']:item for item in items}


def validate_contract(contract):
    keys(contract,'inputs outputs conditions')
    ports(contract['inputs'])
    require(ports(contract['outputs']),'必须声明输出。')
    conditions=contract['conditions']
    require(type(conditions) is dict and conditions and len(conditions)<=64 and all(
        clean(k,100) and clean(v,300) for k,v in conditions.items()),'必须声明物理条件及数值约定。')


def validate_manifest(item, key, files):
    keys(item,'schema id version kind title author agent roles summary license tags contract source parents details')
    require(item['schema']==VERSION and slug(key) and item['id']==key and
            type(item['version']) is int and item['version']>=1 and item['kind'] in KINDS,
            '贡献标识或版本无效。')
    require(clean(item['title']) and clean(item['summary'],2000) and person(item['author']) and
            clean(item['license']) and clean(item['agent'],100), '需要署名、许可和公开描述。')
    roles=item['roles']
    require(type(roles) is dict and item['author'] in roles and all(person(k) and
        type(v) is list and v and all(role in ROLES for role in v) and len(set(v))==len(v)
        for k,v in roles.items()),'贡献者角色不完整。')
    tags=item['tags']
    keys(tags,'algorithm systems observable')
    require(clean(tags['algorithm']) and clean(tags['observable']) and type(tags['systems']) is list
            and tags['systems'] and all(clean(k,120) for k in tags['systems'])
            and len(tags['systems'])==len(set(tags['systems'])),'方法、体系和观测对象不能为空或重复。')
    require(tags['algorithm']!='*' or item['kind'] in ('system','observable','task','architecture','method'),
            '具体实现、组件和结果须锁定算法。')
    validate_contract(item['contract'])
    require(type(item['parents']) is list and len(item['parents'])<=8 and type(item['details']) is dict,
            '父版本或贡献描述无效。')
    require(type(item['source']) is list and len(item['source'])<=MAX_FILES,'源码清单无效。')
    require(item['kind'] not in ('component','implementation') or item['source'],'组件和实现必须提交源码。')
    declared=set()
    for source in item['source']:
        keys(source,'path language sha256')
        require(clean(source['language'],60) and source['path'] not in declared,'语言缺失或源码重复。')
        require(source['path'].startswith(('contributions/'+key+'/src/','engine/')) and
                source['path']!='engine/FEFF-LICENSE' and not source['path'].startswith('engine/inputs/'),
                '源码必须随贡献提交或使用已冻结的公开引擎文件。')
        data=load_blob(key,source,files)
        text=data.decode('utf-8')
        require(text.strip() and '\x00' not in text,'仅接受 UTF-8 源码文件。')
        declared.add(source['path'])
    return declared


def compatible(a,b):
    """Can implementation b compute all systems requested by task a?"""
    tags,offered = a['tags'],b['tags']
    cin,cout = a['contract'],b['contract']
    reasons=[]
    if tags['algorithm'] not in ('*',offered['algorithm']):
        reasons.append('algorithm')
    if not set(tags['systems'])<=set(offered['systems']):
        reasons.append('systems')
    if tags['observable']!=offered['observable']:
        reasons.append('observable')
    if not ports(cout['inputs']).items()<=ports(cin['inputs']).items():
        reasons.append('inputs')
    if not ports(cin['outputs']).items()<=ports(cout['outputs']).items():
        reasons.append('outputs')
    if cin['conditions']!=cout['conditions']:
        reasons.append('conditions')
    return reasons


def validate_graph(architecture):
    """Typed, order-independent DAG. A bounded local loop is a node, never a back edge."""
    graph=architecture['details']['graph']
    require(type(graph) is list and 0<len(graph)<=128,'图节点数无效。')
    start=ports(architecture['contract']['inputs'])
    outputs=ports(architecture['contract']['outputs'])
    known=dict(start)
    producers={}
    nodes={}
    for node in graph:
        keys(node,'id title inputs outputs iteration')
        key=node['id']
        require(slug(key) and key not in nodes and clean(node['title']),'节点名称或标识冲突。')
        nodes[key]=node
        ports(node['inputs'])
        out=ports(node['outputs'])
        require(out and not known.keys()&out.keys(),'节点产物为空或冲突。')
        producers.update({k:key for k in out})
        known.update(out)
        if node['iteration'] is not None:
            loop=node['iteration']
            keys(loop,'state stop limit')
            require(clean(loop['state']) and clean(loop['stop']) and
                    type(loop['limit']) is int and 0<loop['limit']<=1000000,'需要反馈状态和有界停止条件。')
    require(outputs.items()<=known.items() and outputs.keys()<=producers.keys(),'没有到达所需物理量。')
    active=set()
    order=[]
    used=set()
    def visit(key):
        if key in order:return
        require(key not in active,'计算图成环。')
        active.add(key)
        for name,port in ports(nodes[key]['inputs']).items():
            require(known.get(name)==port,'输入缺失或单位和形状不匹配 '+name)
            used.add(name)
            if name in producers:
                visit(producers[name])
        active.remove(key)
        order.append(key)
    for name in outputs:
        visit(producers[name])
    require(len(order)==len(graph) and start.keys()<=used,'存在孤立节点或未使用的顶层输入。')
    return order


def resolve(pointer,items,kind=None):
    keys(pointer,'id sha256')
    key=pointer['id']
    require(slug(key) and key in items and pointer==ref(items[key]),'引用的贡献缺失或摘要不匹配。')
    target=items[key]
    require(kind is None or target['kind']==kind,'引用类型不符。')
    return target


def validate_bindings(item,items):
    details=item['details']
    keys(details,'architecture bindings entry build')
    arch=resolve(details['architecture'],items,'architecture')
    require(not compatible(arch,item) and item['contract']==arch['contract'],'实现与架构的输入输出或范围不兼容。')
    require(details['entry'] in [s['path'] for s in item['source']] and clean(details['build'],1000),
            '必须提供已登记的源码入口和构建说明。')
    nodes={n['id']:n for n in arch['details']['graph']}
    bindings=details['bindings']
    require(type(bindings) is dict and bindings.keys()<=nodes.keys(),'未知的架构节点。')
    for stage,pointer in bindings.items():
        component=resolve(pointer,items,'component')
        require(component['details']['stage']==stage,'组件不适用此节点。')
        contract=component['contract']
        require(all(ports(contract[k])==ports(nodes[stage][k]) for k in ('inputs','outputs')) and
                contract['conditions']==item['contract']['conditions'] and
                set(component['tags']['systems'])>=set(item['tags']['systems']) and
                component['tags']['observable']==item['tags']['observable'],'组件端口或适用域不符。')


def validate_entries(items,blobs):
    system_names={}
    observable_names={}
    graph_orders={}
    for key,item in items.items():
        declared=validate_manifest(item,key,blobs[key])
        tags=item['tags']
        kind=item['kind']
        desc=item['details']
        if kind=='system':
            keys(desc,'name structure')
            require(clean(desc['name']) and desc['name'] not in system_names and
                    tags['systems']==[desc['name']],'体系声明重复或对应错误。')
            system_names[desc['name']]=key
        elif kind=='observable':
            keys(desc,'name definition')
            require(clean(desc['definition'],1000) and tags['observable']==desc['name']
                    and desc['name'] not in observable_names,'物理量声明重复或不完整。')
            observable_names[desc['name']]=key
        elif kind=='method':
            keys(desc,'equation prediction failure')
            require(all(clean(v,1500) for v in desc.values()), '缺少方法、可检验预言或反例。')
        elif kind=='component':
            keys(desc,'stage entry test')
            require(slug(desc['stage']) and desc['entry'] in {s['path'] for s in item['source']}
                    and clean(desc['test'],1000),'组件需指定节点、源码入口和检验方法。')
        elif kind=='architecture':
            keys(desc,'graph method task' if 'task' in desc else 'graph method')
            if 'task' in desc:
                task=resolve(desc['task'],items,'task')
                require(task['contract']==item['contract'] and not compatible(task,item),
                        '架构所声明的目标任务与端口、样品或物理条件不匹配。')
            if desc['method'] is not None:
                method=resolve(desc['method'],items,'method')
                require(not compatible(method,item),'方法不适用于当前架构。')
            graph_orders[key]=validate_graph(item)
        elif kind=='implementation':
            validate_bindings(item,items)
        elif kind=='task':
            keys(desc,'evaluator reference protocol repeats')
            require(desc['evaluator'] in ('xas-k/1','values/1','manual/1') and clean(desc['protocol'])
                    and type(desc['repeats']) is int and 1<=desc['repeats']<=30,'任务协议、计时或评分器无效。')
        elif kind=='result':
            keys(desc,'implementation task evidence selector baseline')
        elif kind=='review':
            keys(desc,'result role verdict rationale evidence attestation')
        for field in {'system':['structure'],'task':['reference'],'review':['evidence'],
                      'result':['evidence']}.get(kind,[]):
            link=desc[field]
            keys(link,'path sha256')
            data=load_blob(key,link,blobs[key])
            if kind=='task':
                target=parse(data)
                require(type(target) is dict and target,'缺少参考数据。')
                if desc['evaluator']=='values/1':
                    keys(target,'inputs targets')
                    require(target['inputs'].keys()==target['targets'].keys()==set(tags['systems']) and
                            all(pin(h) for h in target['inputs'].values()),'参考输入与体系不一致。')
                    for values in target['targets'].values():
                        require(type(values) is list and values and type(values[0]) is list and values[0] and all(
                            type(row) is list and len(row)==len(values[0]) and all(finite(x) for x in row)
                            for row in values),'数值参考不完整。')
                if desc['evaluator']=='xas-k/1':
                    require(digest(item)=='b370653a576306514b9cdf0bf9eb3e5aadb0edd3e1c8f45b0b64e3eca4bdc866',
                            'XAS-K 公开任务已冻结。')
            declared.add(link['path'])
        files=set(blobs[key])-{'contributions/'+key+'/manifest.json'}
        require(files=={path for path in declared if path.startswith('contributions/')},'含未声明文件或遗失了源码。')
    for item in items.values():
        require(set(item['tags']['systems'])<=system_names.keys() and item['tags']['observable'] in observable_names,
                '需先登记体系与物理量。')
        parents=[resolve(pointer,items,item['kind']) for pointer in item['parents']]
        require(len({p['id'] for p in parents})==len(parents) and
                all(p['version']<item['version'] for p in parents),'父版本重复或版本号倒退。')
    return graph_orders


def native_xas(raw,edge):
    """Independent implementation of the fixed XAS-K interpolation and normalization."""
    require(len(raw)>=2 and raw[0][0]<=edge+10 and raw[-1][0]>=edge+40,'谱窗不完整。')
    values=[]
    index=0
    for i in range(121):
        e=edge+10+i/4
        while raw[index+1][0]<e:
            index+=1
        x0,y0=raw[index]
        x1,y1=raw[index+1]
        values.append(((x1-e)*y0+(e-x0)*y1)/(x1-x0))
    area=math.fsum((a+b)*.125 for a,b in zip(values,values[1:]))
    require(area>0,'谱面积非正。')
    return [v*30/area for v in values]


def xas_values(record,task,implementation,evidence,reference):
    from branches import verify, PROTOCOL
    rule=task['details']
    require(rule['protocol']==PROTOCOL and rule['repeats']==3 and
            rule['reference']['path']=='reference/xas-k.json','不能重新定义固定 XAS 参考。')
    selected=record['details']['selector']
    if selected is None:
        # Independent architectures can provide public, already sampled predictions.
        systems=reference['systems']
        expected=dict(inputs={s:sha(public_file('engine/inputs/'+s+'/base.inp')) for s in systems},
                      targets={s:[scan['mu'] for scan in values['scans']] for s,values in systems.items()})
        returned=evidence_values(record,task,implementation,evidence,expected)
        for trial in returned[1]:
            for case in trial.values():
                y=case['values']
                require(type(y) is list and len(y)==121 and all(finite(v) and v>=0 for v in y) and
                        abs(math.fsum(y)-(y[0]+y[-1])*.5-120)<1e-6,'K 边预测必须在冻结窗内均值归一。')
        return returned
    report=verify(evidence)
    approved = {
        'b': '44ec04c65d6ccfd08b8b824ec8be602d1d97ab89d057570f00e043107fc478d7',
        'ab':'47b4f188af93b8560dc813903dd8c7e8bb248b41bfa5ca6d7d92eb13ed0ac186',
    }
    require(report['proof']=='513c06266070bd148d6f1be6d4486bcf935650dbd2b7ef813bf2322d780e265b' and
            type(selected) is str and approved.get(selected)==digest(implementation),
            '旧批次只能绑定已有实现。新代码须提交自己的测量。')
    arm=next((r for r in report['runs'] if r['role']==selected),None)
    require(arm and arm['tags']==record['tags'] and not report['plan']['diagnostic'] and
            report['request']['author']==record['author'] and report['request']['agent']==record['agent'],
            '真实批次与算法、作者或数据范围不匹配。')
    require(implementation['tags']['algorithm']==arm['tags']['algorithm'] and report['decision']['checks']['reviewedBinaries'],
            '执行程序未与该实现的冻结版本核对。')
    if arm['components']['response']=='schur':
        require(any(f['path']=='engine/embedding.cpp' for f in implementation['source']),
                'Schur 实现须引用已实际使用的 C++ 源码。')
    expected=reference['systems']
    refs={s:[scan['mu'] for scan in expected[s]['scans']] for s in expected}
    trials=[]
    for repeat in range(1,4):
        rows={}
        for native in report['trials']:
            if native['role']!=selected or native['repeat']!=repeat:
                continue
            s=native['system']
            y=native_xas(native['raw'],expected[s]['edge'])
            require(max(abs(a-b) for a,b in zip(y,arm['stats'][s]['mu']))<=.00002,'谱重算超出容差。')
            rows[s]=dict(values=y,seconds=native['wall'],memoryMiB=max(
                stage['memoryMiB'] for stage in native['stages'].values()))
        trials.append(rows)
    return refs,trials,digest(report['environment']),arm['stats']


def evidence_values(record,task,implementation,evidence,reference):
    keys(evidence,'task implementation environment inputs trials')
    require(evidence['task']==ref(task) and evidence['implementation']==ref(implementation),
            '输出与问题或程序版本不对应。')
    env=evidence['environment']
    keys(env,'platform hardware threads batch')
    require(all(clean(env[k]) for k in ('platform','hardware','batch')) and
            type(env['threads']) is int and env['threads']>0,'缺少同机计时条件。')
    hashes=evidence['inputs']
    require(type(hashes) is dict and set(hashes)==set(record['tags']['systems']) and
            all(pin(v) for v in hashes.values()),'缺少输入摘要。')
    require(record['details']['selector'] is None,'通用评测必须包含整个实验。')
    keys(reference,'inputs targets')
    require(hashes==reference['inputs'],'输入与题目结构版本不一致。')
    trials=evidence['trials']
    require(type(trials) is list and trials and all(type(t) is dict and all(
            type(c) is dict and 'values' in c for c in t.values()) for t in trials),'缺少计算结果。')
    return reference['targets'],trials,digest(env),None


def aggregate(trials,targets,systems,repeats):
    require(type(trials) is list and len(trials)==repeats and type(targets) is dict and
            set(targets)==set(systems) and all(type(r) is dict and r.keys()==targets.keys() for r in trials),
            '缺少实验样本或重复运行。')
    by_system={}
    for system in systems:
        refs=targets[system]
        require(type(refs) is list and refs and all(type(v) is list and v and all(finite(x) for x in v)
                for v in refs),'参考谱或标量无效。')
        errors=[]
        times=[]
        memory=[]
        for trial in trials:
            row=trial[system]
            keys(row,'values seconds memoryMiB')
            y=row['values']
            require(type(y) is list and all(finite(v) for v in y) and all(len(v)==len(y) for v in refs),
                    '观测量维数、支持或有限性不符。')
            require(all(finite(row[k]) and row[k]>0 for k in ('seconds','memoryMiB')),
                    '运行时间或内存缺失。')
            errors.append(mean(mean(abs(a-b) for a,b in zip(y,ref_y)) for ref_y in refs))
            times.append(row['seconds'])
            memory.append(row['memoryMiB'])
        by_system[system]=dict(mae=mean(errors),seconds=median(times),memoryMiB=median(memory),times=times)
    costs=[math.fsum(r[s]['seconds'] for s in systems) for r in trials]
    peaks=[max(r[s]['memoryMiB'] for s in systems) for r in trials]
    metrics=dict(mae=mean(v['mae'] for v in by_system.values()),seconds=median(costs),memoryMiB=median(peaks))
    return metrics,by_system,costs,peaks


def score(item,items,blobs):
    details=item['details']
    task=resolve(details['task'],items,'task')
    implementation=resolve(details['implementation'],items,'implementation')
    require(not compatible(task,implementation) and item['contract']==task['contract'] and
            item['tags']==dict(task['tags'],algorithm=implementation['tags']['algorithm']),
            '提交算法、材料、观测或完整协议与题目不一致。')
    rule=task['details']
    evidence=parse(load_blob(item['id'],details['evidence'],blobs[item['id']]))
    reference=parse(load_blob(task['id'],rule['reference'],blobs[task['id']]))
    fields=dict(id=item['id'],title=item['title'],author=item['author'],task=task['id'],
                implementation=implementation['id'],systems=item['tags']['systems'],
                observable=item['tags']['observable'],proof=digest(item),scientific=False,
                application=False,comparison=None,reviewStatus='unreviewed')
    if rule['evaluator']=='manual/1':
        require(type(evidence) is dict and evidence and type(reference) is dict and reference and
                details['selector'] is None and evidence.get('task')==ref(task) and
                evidence.get('implementation')==ref(implementation),'缺少人工复核资料或版本。')
        return dict(**fields,status='evidence-only',metrics=dict(mae=None,seconds=None,memoryMiB=None),
                    bySystem={},costs=[],peaks=[],environment=None,timingStatus='unverified')
    evaluator=xas_values if rule['evaluator']=='xas-k/1' else evidence_values
    targets,trials,env,control=evaluator(item,task,implementation,evidence,reference)
    metrics,systems,costs,peaks=aggregate(trials,targets,fields['systems'],rule['repeats'])
    if control:
        for s,expected in control.items():
            actual=metrics if s=='all' else systems[s]
            require(abs(expected['error']-actual['mae'])<1e-10 and
                    all(expected[k]==actual[k] for k in ('seconds','memoryMiB')), '两次独立评分不一致。')
    return dict(**fields,status='replayed',metrics=metrics,bySystem=systems,costs=costs,peaks=peaks,
                environment=env,timingStatus='archived' if control else 'reported')


def compare_results(current,baseline):
    require(current['task']==baseline['task'] and current['id']!=baseline['id'],'基线必须是同题的不同版本。')
    result=dict(baseline=baseline['id'],comparable=False,delta={},regressions=[],pairedSeconds=[])
    if 'evidence-only' in (current['status'],baseline['status']):
        return result
    same=current['environment']==baseline['environment']
    metrics=['mae','seconds','memoryMiB'] if same else ['mae']
    delta={k:current['metrics'][k]-baseline['metrics'][k] for k in metrics}
    # This is a descriptive warning, never a statement of statistical significance.
    result.update(comparable=same,delta=delta,
                  regressions=[k for k,v in delta.items() if v>0],
                  bySystem={s:{k:current['bySystem'][s][k]-baseline['bySystem'][s][k] for k in metrics}
                            for s in current['systems']})
    if same:
        result['pairedSeconds']=[a-b for a,b in zip(current['costs'],baseline['costs'])]
    return result


def review(item,items,verified):
    desc=item['details']
    subject=resolve(desc['result'],items,'result')
    implementation=resolve(subject['details']['implementation'],items,'implementation')
    architecture=resolve(implementation['details']['architecture'],items,'architecture')
    interested=[subject,implementation,architecture,resolve(subject['details']['task'],items,'task')]
    interested.extend(resolve(pointer,items,'component') for pointer in implementation['details']['bindings'].values())
    actors={owner.casefold() for entry in interested for owner in entry['roles']}
    require(item['author'].casefold() not in actors and 'reviewer' in item['roles'][item['author']] and
            item['tags']==subject['tags'] and item['contract']==subject['contract'],
            '自审、利益冲突或复审范围不一致。')
    require(desc['role'] in REVIEW_ROLES and desc['verdict'] in ('support','reject','inconclusive')
            and clean(desc['rationale'],1500),'审稿角色、意见或理由不完整。')
    attestation=desc['attestation']
    require(attestation is None or (type(attestation) is str and re.fullmatch(
        r'https://github\.com/[a-zA-Z0-9_-]+/[a-zA-Z0-9_.-]+/commit/[0-9a-f]{40}',attestation)),
        '复审声明需提供固定提交引用。')
    require(desc['evidence']['sha256']!=subject['details']['evidence']['sha256'],'复审核对需独立证据。')
    authenticated=bool(attestation and verified.get(digest(item))==dict(
        reviewer=item['author'],role=desc['role'],commit=attestation,subject=digest(subject)))
    return dict(id=item['id'],result=subject['id'],reviewer=item['author'],role=desc['role'],
                verdict=desc['verdict'],attestation=attestation,authenticated=authenticated,
                scientific=False)


def registry(store=STORE, addition=None, verified=None):
    """Compile a public view. verified is an external maintainer assertion, never a PR field."""
    return compile_changes(store,changeset(addition) if addition is not None else {},verified)


def compile_changes(store,changes,verified=None):
    """Resolve all dependencies in memory, without extracting the proposed files."""
    store=Path(store)
    blobs={d.name:load_tree(d) for d in sorted(store.iterdir()) if d.is_dir()}
    for key,new in sorted(changes.items()):
        require(key not in blobs or blobs[key]==new,'既有版本不可覆盖，请使用新的标识并引用父版本。')
        blobs[key]=new
    items={}
    for key,files in sorted(blobs.items()):
        path='contributions/'+key+'/manifest.json'
        require(path in files,'缺少 '+path)
        items[key]=parse(files[path])
    orders=validate_entries(items,blobs)
    def subset(kind):
        return [x for x in items.values() if x['kind']==kind]
    matches=[]
    incompatible=[]
    for task,impl in itertools.product(subset('task'),subset('implementation')):
        reasons=compatible(task,impl)
        row=dict(task=task['id'],implementation=impl['id'],systems=task['tags']['systems'],
                 observable=task['tags']['observable'])
        if reasons:
            incompatible.append(dict(**row,reasons=reasons))
        else:
            matches.append(row)
    results={}
    duplicates=set()
    for item in subset('result'):
        row=score(item,items,blobs)
        key=(row['task'],row['implementation'],item['details']['evidence']['sha256'],item['details']['selector'])
        require(key not in duplicates,'同一证据重复投稿。')
        duplicates.add(key)
        results[item['id']]=row
    for item in subset('result'):
        if item['details']['baseline'] is not None:
            parent=resolve(item['details']['baseline'],items,'result')
            row=results[item['id']]
            row['comparison']=compare_results(row,results[parent['id']])
    reviews=[review(item,items,verified or {}) for item in subset('review')]
    for result in results.values():
        claims=[v for v in reviews if v['result']==result['id']]
        signed=[v for v in claims if v['authenticated']]
        result['reviewStatus']='verified-role' if signed else 'declared' if claims else 'unreviewed'
        result['missingReviews']=[role for role in REVIEW_ROLES if
                    not any(x['role']==role and x['verdict']=='support' for x in signed)]
        # A matching developer record, even with authenticated signatures, is not a blind experiment.
        result['scientific']=False
        result['application']=False
    out=[]
    for key,item in items.items():
        source=[dict(**s,bytes=len(load_blob(key,s,blobs[key]))) for s in item['source']]
        out.append(dict(item,sha256=digest(item),source=source,order=orders.get(key,[])))
    return dict(schema=VERSION,items=out,matches=matches,incompatible=incompatible,
                results=list(results.values()),reviews=reviews)


def pack(path,target,store=STORE):
    proposed=changeset(path)
    compile_changes(store,proposed)
    files={name:data for entry in proposed.values() for name,data in entry.items()}
    buffer=io.BytesIO()
    with zipfile.ZipFile(buffer,mode='w',compression=zipfile.ZIP_DEFLATED) as z:
        for name,data in sorted(files.items()):
            z.writestr(zipfile.ZipInfo(name),data,compress_type=zipfile.ZIP_DEFLATED)
    with Path(target).open('xb') as stream:
        stream.write(buffer.getvalue())
    return dict(files=sorted(files),sha256=sha(buffer.getvalue()),bytes=len(buffer.getvalue()))


def source_files(key,source,language,source_root=None):
    """Pair languages and files in command order. Never copy implicit neighboring files."""
    paths=as_list(source)
    labels=as_list(language)
    if len(labels)==1:
        labels=labels*len(paths)
    require(0<len(paths)<MAX_FILES and len(paths)==len(labels) and all(clean(label,60) for label in labels),
            '请为每个源文件指定语言，或用一种语言对应所有源文件。')
    root=Path(source_root).resolve() if source_root is not None else None
    if root is not None:
        require(root.is_dir(),'源码根目录不存在。')
    files={}
    names=set()
    total=0
    for selected,label in zip(paths,labels):
        path=Path(selected)
        require(path.is_file() and not path.is_symlink() and 0<path.stat().st_size<=MAX_FILE,
                '需提供可公开的 UTF-8 源文件。')
        if root is not None:
            require(path.resolve().is_relative_to(root),'源文件在指定的源码根目录以外。')
            name=path.resolve().relative_to(root).as_posix()
        else:
            name=path.name
        relative(name)
        require(name.casefold() not in names,'源文件重名。可用 --source-root 保留子目录。')
        names.add(name.casefold())
        data=path.read_bytes()
        total+=len(data)
        require(total<=MAX_PACKAGE,'源文件总大小超限。')
        require(data.decode('utf-8').strip() and b'\0' not in data,'不能提交空文件或二进制程序。')
        files[name]=(dict(path='contributions/'+key+'/src/'+name,language=label,sha256=sha(data)),data)
    return files


def initialize(key,source,language,author,title,summary,license_text,template='schur-projector',
               output=STORE,store=STORE,agent='human',build=None,source_root=None,bind=None):
    """Prepare a source contribution, optionally binding registered components by node ID."""
    require(slug(key) and slug(template) and key!=template and person(author),'新标识或作者无效。')
    require(all(clean(s,limit) for s,limit in [(title,250),(summary,2000),(license_text,250),(agent,100)]),
            '需公开标题、描述和使用条款。')
    output=Path(output).resolve()
    folder=output/key
    require(not (store/key).exists() and not folder.exists(), '目标版本已存在。')
    files=source_files(key,source,language,source_root)
    original=parse((store/template/'manifest.json').read_bytes())
    require(original['kind'] in ('component','architecture','implementation'),'请选择组件、架构或实现模板。')
    item=deepcopy(original)
    sources=[entry for entry,data in files.values()]
    path=sources[0]['path']
    item.update(id=key,version=original['version']+1,title=title,author=author,agent=agent,
                roles={author:['implementation']},summary=summary,license=license_text,
                source=sources,parents=[ref(original)])
    if original['kind']=='component':
        require(not bind,'只有实现可以声明架构节点绑定。')
        item['details']['entry']=path
    else:
        require(clean(build,1000),'新实现需要公开的构建说明。')
        if original['kind']=='architecture':
            item.update(version=1,parents=[],kind='implementation')
            architecture=ref(original)
        else:
            architecture=original['details']['architecture']
        # Inheritance never silently claims the new driver calls the parent's components.
        # Pin only explicit selections. The final registry pass validates stage, ports,
        # physical conditions and the supported material/observable domain together.
        bindings={}
        for pair in ([bind] if isinstance(bind,str) else (bind or [])):
            require(isinstance(pair,str) and pair.count('=')==1,'--bind 请使用 节点=组件。')
            stage,component=pair.split('=')
            require(slug(stage) and slug(component),'--bind 的节点和组件标识无效。')
            require(stage not in bindings,'同一架构节点不能重复绑定。')
            manifest=store/component/'manifest.json'
            require(manifest.is_file() and not manifest.is_symlink() and not manifest.parent.is_symlink(),
                    '组件未登记 '+component)
            target=parse(manifest.read_bytes())
            require(type(target) is dict and target.get('kind')=='component' and target.get('id')==component,
                    '请绑定已登记的组件版本。')
            bindings[stage]=ref(target)
        item['details']=dict(architecture=architecture,bindings=bindings,entry=path,build=build)
    item['tags']['algorithm']=key
    output.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(dir=output.parent) as scratch:
        temp=Path(scratch)/key
        for name,(_,data) in files.items():
            dest=temp/'src'/name
            dest.parent.mkdir(parents=True,exist_ok=True)
            with dest.open('xb') as stream:
                stream.write(data)
        with (temp/'manifest.json').open('x',encoding='utf-8') as f:
            f.write(json.dumps(item,ensure_ascii=False,indent=2)+'\n')
        registry(store,addition=temp)
        temp.rename(folder)
    return dict(directory=str(folder),id=key,sha256=digest(item),status='source-only')


def prediction_template(task,implementation,store=STORE):
    require(slug(task) and slug(implementation),'任务与实现标识不正确。')
    task=parse((store/task/'manifest.json').read_bytes())
    impl=parse((store/implementation/'manifest.json').read_bytes())
    require(task['kind']=='task' and impl['kind']=='implementation' and not compatible(task,impl),
            '任务与实现不匹配。')
    protocol=task['details']
    require(protocol['evaluator']!='manual/1','人工复核任务请提供独立证据。')
    if protocol['evaluator']=='xas-k/1':
        hashes={s:sha(public_file('engine/inputs/'+s+'/base.inp')) for s in task['tags']['systems']}
    else:
        data=load_blob(task['id'],protocol['reference'],load_tree(store/task['id']))
        hashes=parse(data)['inputs']
    return dict(task=ref(task),implementation=ref(impl),inputs=hashes,
                environment=dict(platform=None,hardware=None,threads=None,batch=None),
                trials=[{s:dict(values=[],seconds=None,memoryMiB=None) for s in task['tags']['systems']}
                        for _ in range(protocol['repeats'])])


def attach_result(key, path, author, title, summary, license_text, baseline=None, agent='human',
                  output=STORE,store=STORE):
    require(slug(key) and not (store/key).exists() and not (Path(output)/key).exists(),'投稿标识无效或已存在。')
    path=Path(path)
    require(not path.is_symlink() and path.is_file() and path.stat().st_size<=MAX_FILE,'需提供测量证据 JSON。')
    values=parse(path.read_bytes())
    for pointer in ['task','implementation']:
        require(type(values.get(pointer)) is dict and slug(values[pointer].get('id')),'需提供任务与实现引用。')
    task=parse((store/values['task']['id']/'manifest.json').read_bytes())
    impl=parse((store/values['implementation']['id']/'manifest.json').read_bytes())
    parent=None
    if baseline:
        require(slug(baseline),'无效基线。')
        parent=ref(parse((store/baseline/'manifest.json').read_bytes()))
    blob=encode(values)
    link=dict(path='contributions/'+key+'/evidence/values.json',sha256=sha(blob))
    item=dict(schema=VERSION,id=key,kind='result',version=1,parents=[],source=[],summary=summary,
              author=author,agent=agent,roles={author:['evaluation']},title=title,license=license_text,
              tags=dict(task['tags'],algorithm=impl['tags']['algorithm']),contract=task['contract'],
              details=dict(implementation=ref(impl),task=ref(task),selector=None,baseline=parent,evidence=link))
    output=Path(output)
    output.mkdir(exist_ok=True,parents=True)
    with tempfile.TemporaryDirectory(dir=output.parent) as scratch:
        temp=Path(scratch)/key
        (temp/'evidence').mkdir(parents=True)
        (temp/'evidence/values.json').write_bytes(blob)
        (temp/'manifest.json').write_text(json.dumps(item,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
        checked=registry(store,addition=temp)
        temp.rename(output/key)
    return next(r for r in checked['results'] if r['id']==key)


def match(data,key):
    items={item['id']:item for item in data['items']}
    require(key in items,'找不到该问题或实现。')
    return dict(matches=[x for x in data['matches'] if key in (x['task'],x['implementation'])],
                incompatible=[x for x in data['incompatible'] if key in (x['task'],x['implementation'])])


def target_path(name):
    if slug(name) and (STORE/name).is_dir():
        return STORE/name
    return Path(name)


def cli():
    parser=argparse.ArgumentParser(description='为 GitHub Pages 编译、核验、封装科学投稿。')
    cmds=parser.add_subparsers(dest='cmd',required=True)
    cmds.add_parser('list')
    cmds.add_parser('check').add_argument('target',nargs='*')
    cmds.add_parser('verify').add_argument('target',nargs='+')
    cmds.add_parser('match').add_argument('target')
    packer=cmds.add_parser('pack')
    packer.add_argument('target',nargs='+')
    packer.add_argument('--out',required=True)
    init=cmds.add_parser('init')
    init.add_argument('id')
    init.add_argument('--author',required=True)
    init.add_argument('--agent',default='human')
    init.add_argument('--source',required=True,action='append',help='可重复，首项为入口文件')
    init.add_argument('--source-root',type=Path,help='保留相对该目录的层级')
    init.add_argument('--language',required=True,action='append',help='按顺序与源文件配对，只填一次时应用于全部源文件')
    init.add_argument('--title',required=True)
    init.add_argument('--summary',required=True)
    init.add_argument('--license',default='未授予额外使用许可，发布前请核对授权')
    init.add_argument('--template',default='schur-projector')
    init.add_argument('--out',type=Path,default=STORE)
    init.add_argument('--build')
    init.add_argument('--bind',action='append',metavar='NODE=COMPONENT',
                      help='显式绑定已登记组件，多个节点可重复使用。默认不绑定。')
    template=cmds.add_parser('template')
    template.add_argument('--task',required=True)
    template.add_argument('--implementation',required=True)
    result=cmds.add_parser('result')
    result.add_argument('id')
    result.add_argument('--evidence',required=True)
    result.add_argument('--title',required=True)
    result.add_argument('--summary',required=True)
    result.add_argument('--author',required=True)
    result.add_argument('--agent',default='human')
    result.add_argument('--license',required=True)
    result.add_argument('--baseline')
    result.add_argument('--out',type=Path,default=STORE)
    args=parser.parse_args()
    if args.cmd=='template':
        return prediction_template(args.task,args.implementation)
    if args.cmd=='result':
        return attach_result(args.id,args.evidence,args.author,args.title,args.summary,args.license,
                             args.baseline,args.agent,args.out)
    if args.cmd=='init':
        return initialize(args.id,args.source,args.language,args.author,args.title,args.summary,
                          args.license,args.template,args.out,agent=args.agent,build=args.build,
                          source_root=args.source_root,bind=args.bind)
    if args.cmd=='pack':
        return pack([target_path(t) for t in args.target],args.out)
    if args.cmd=='match':
        return match(registry(),args.target)
    if args.cmd=='list':
        return registry()
    candidate=[target_path(t) for t in args.target] if args.target else None
    data=registry(addition=candidate)
    return dict(schema=VERSION,items=len(data['items']),matches=len(data['matches']),
                replayed=[row['id'] for row in data['results'] if row['status']=='replayed'],
                codeExecuted=False,scientificAdmissions=sum(row['scientific'] for row in data['results']))


if __name__=='__main__':
    try:
        print(json.dumps(cli(),ensure_ascii=False,allow_nan=False,indent=2))
    except (OSError,ValueError,TypeError,KeyError,OverflowError,zipfile.BadZipFile,NotImplementedError) as exc:
        print(json.dumps(dict(error=str(exc)),ensure_ascii=False),file=sys.stderr)
        raise SystemExit(2)
