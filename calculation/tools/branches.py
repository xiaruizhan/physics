"""OFP branch experiments. Requests are declarative. Only trusted local modules can run."""
import argparse
import bisect
import hashlib
import itertools
import json
import math
from pathlib import Path
from copy import deepcopy
import re
from statistics import mean, median
import sys

from branch_runner import (ROOT, MODULES, THREADS, LIMIT, check, deck, execute,
                           programs, read_output, sha, write)
from science import admission, gate
from branch_interfaces import implementations, local_pin

STORE = ROOT/'branching'
PROTOCOL = 'XAS-K/0.2.0'
SCHEMA = 'ofp-branch/1'
OPTIONS = dict(response=dict(stock='原版 LU', blas='加速 LU', schur='Schur 分块'),
               potential=dict(atomic='单程势', scf='自洽势'),
               hole=dict(none='无芯空穴', fsr='终态芯空穴'))
TRACKS = dict(implementation='固定物理与解法', solver='固定物理', physics='开放物理')
TOL = .00002
HEX = re.compile('[a-f0-9]{64}')


def canonical(obj):
    return json.dumps(obj,sort_keys=True,allow_nan=False,separators=(',',':'),ensure_ascii=False)


def digest(obj):
    return hashlib.sha256(canonical(obj).encode()).hexdigest()


def read(path):
    def unique(pairs):
        result = dict(pairs)
        check(len(pairs)==len(result), '不接受重复的 JSON 字段。')
        return result
    def reject(token):
        raise ValueError('不接受非有限值 '+token)
    return json.loads(Path(path).read_text(encoding='utf-8'),object_pairs_hook=unique,parse_constant=reject)


EXTENSIONS = implementations(STORE,read)
OPTIONS['response'].update({k:v['name'] for k,v in EXTENSIONS.items()})


def algorithm(key):
    if key in EXTENSIONS:
        return EXTENSIONS[key]['method']
    return 'schur' if key=='schur' else 'lu'


def keys(d, fields, name):
    check(type(d) is dict and set(d)==set(fields.split()), name+' 缺项或带有额外字段。')


def printable(value, length):
    return (type(value) is str and 0<len(value.strip())<=length and value==value.strip()
            and value.isprintable() and not re.search(r'[<>]|/Users/|/home/|file://|[a-zA-Z]:\\',value))


def checked_reference():
    known = read(ROOT/'reference/reviewed.json')
    for path, pin in known['files'].items():
        check(sha(ROOT/path)==pin,'冻结数据摘要变化 '+path)
    reference = read(ROOT/'reference/xas-k.json')
    check(reference['version']==PROTOCOL and reference['grid']==[10,40,.25], '评测版本不匹配。')
    return reference, known


def title(parts):
    return ' · '.join(choices[parts[k]] for k,choices in OPTIONS.items())


def variant(parts):
    return parts['response']+'-'+parts['hole']+('-scf' if parts['potential']=='scf' else '')


def presets(known):
    """All executable combinations, with historical parent pins where available."""
    frozen = {}
    for mid in known['ids']:
        path = 'submissions/'+mid+'.json'
        model = read(ROOT/path)
        frozen[model['variant']] = dict(id=mid, sha256=known['files'][path])
    entries = []
    for values in itertools.product(*OPTIONS.values()):
        parts = dict(zip(OPTIONS,values))
        name = variant(parts)
        entry = frozen.get(name, dict(id=name,sha256=digest(dict(components=parts,version=SCHEMA))))
        entries.append(dict(**entry,title=title(parts),components=parts,method='feff',variant=name,
                            measured=name in frozen))
    return sorted(entries,key=lambda e:(not e['measured'],e['id']))


def select(request, ref):
    systems = request['systems']
    scans = request['scans']
    for arr in (systems,scans):
        check(type(arr) is list and all(type(k) is str for k in arr)
              and len(arr)==len(set(arr)), '材料或扫描重复、格式无效。')
    check(systems and set(systems)<=ref['systems'].keys(), '必须选择有结构和实验记录的公开标准样。')
    selected = {system:[s['id'] for s in ref['systems'][system]['scans'] if not scans or s['id'] in scans]
                for system in systems}
    check(all(selected.values()) and (not scans or sum(map(len,selected.values()))==len(scans)),
          '所选扫描与材料不匹配，每种材料至少需要一条扫描。')
    return selected


def compile_graph(parts):
    """FEFF couples potential and hole in its input. Express this dependency before dispatch."""
    route = programs(parts)
    nodes = [
        dict(id='structure', inputs=[], output='cluster-angstrom', component='cluster'),
        dict(id='potential', inputs=[], output='scf-policy', component=parts['potential']),
        dict(id='hole', inputs=[], output='hole-policy', component=parts['hole']),
        dict(id='input', inputs=['structure','potential','hole'], output='feff.inp', component='deck'),
    ]
    predecessor = 'input'
    for stage, program in route.items():
        node = dict(id=stage, inputs=[predecessor], output='workspace:'+stage, component=program)
        if stage=='fms':
            node.update(component=parts['response'],program=program)
        if stage=='pot' and parts['potential']=='scf':
            node['iteration'] = dict(limit=35,state='charge-density',stop='Convergence reached in')
        nodes.append(node)
        predecessor = stage
    nodes.extend([
        dict(id='spectrum', inputs=[predecessor], output='absolute-eV-mu', component='xmu'),
        dict(id='experiment', inputs=[], output='reference-scans', component=PROTOCOL),
        dict(id='compare', inputs=['spectrum','experiment'], output='normalized-MAE', component='fixed-window')
    ])
    return nodes


def plan(request):
    """Compile a two- or four-arm plan. The caller cannot supply scores, hardware or a path."""
    optional = ' parent' if isinstance(request,dict) and 'parent' in request else ''
    keys(request,'author agent title hypothesis base changes systems scans track repeats'+optional,'请求')
    check(printable(request['author'],63) and re.fullmatch('[A-Za-z0-9][A-Za-z0-9_-]*',request['author']),
          '请输入研究者的公开用户名。')
    for key,limit in [('agent',48),('title',150),('hypothesis',1000),('base',64)]:
        check(printable(request[key],limit), '请填写公开可读的 '+key+'。')
    check(type(request['repeats']) is int and request['repeats'] in (1,3), '选择 1 次诊断或 3 轮对照。')
    changes = request['changes']
    track = request['track']
    check(type(track) is str and track in TRACKS, '未知赛道。')
    check(type(changes) is list and len(changes) in (1,2), '请选择一个或两个独立改动。')
    ref,known = checked_reference()
    selected = select(request,ref)
    options = presets(known)
    parent = next((e for e in options if e['id']==request['base']),None)
    check(parent, '父版本未登记。')
    root = parent['components']
    if optional:
        link = request['parent']
        keys(link,'id role hash','前代结果')
        check(type(link['id']) is str and re.fullmatch('branch-[a-f0-9]{20}',link['id']) and
              link['role'] in ('a','b','ab') and type(link['hash']) is str and HEX.fullmatch(link['hash']),
              '前代结果缺少正确的版本摘要。')
    touched = {}
    for change in changes:
        check(type(change) is dict and len(change)==1, '每个分支必须只改一个组件。')
        k,v = next(iter(change.items()))
        check(k in OPTIONS and type(v) is str and v in OPTIONS[k], '未登记为可执行组件。')
        check(k not in touched, '两个改动覆盖相同节点，不能直接合并。')
        check(v!=root[k], '新组件与父版本相同。')
        if track!='physics':
            check(k=='response', '固定物理赛道不能改变电子势或芯空穴。')
        if track=='implementation':
            check(algorithm(v)==algorithm(root[k])!='other', '实现赛道要求相同的数学解法。')
        touched[k]=v
    observable = read(ROOT/'tasks/xas-k.json')['observable']
    patches = [dict(),*changes]+([touched] if len(changes)==2 else [])
    branches = []
    for role,patch in zip(('base','a','b','ab'),patches):
        parts = dict(root,**patch)
        option = next(e for e in options if e['components']==parts)
        if role=='base':
            parents = [request['parent']['hash'] if optional else parent['sha256']]
        else:
            parents = [n['hash'] for n in (branches[1:] if role=='ab' else branches[:1])]
        inputs = {s:hashlib.sha256(deck(s,parts)).hexdigest() for s in selected}
        item = dict(role=role,title=title(parts),components=parts,parents=parents,
                    preset=option['id'],inputs=inputs,change=patch,graph=compile_graph(parts),
                    tags=dict(algorithm=variant(parts),systems=sorted(selected),observable=observable))
        if parts['response'] in EXTENSIONS:
            item['implementation'] = EXTENSIONS[parts['response']]
        branches.append(dict(**item,hash=digest(item)))
    # Counterbalance treatment order. Within each arm sum the same samples before trial medians.
    roles = [item['role'] for item in branches]
    schedule = []
    for i in range(request['repeats']):
        order = [roles,roles[::-1],roles[1:]+roles[:1]][i]
        for role in order:
            schedule.extend(dict(repeat=i+1,role=role,system=s) for s in selected)
    full = all(len(selected.get(s,[]))==len(d['scans']) for s,d in ref['systems'].items())
    frozen = dict(schema=SCHEMA, protocol=PROTOCOL,task='xas-k',track=track,grid=ref['grid'],
                  systems=selected, edges={s:ref['systems'][s]['edge'] for s in selected},
                  diagnostic=not full or request['repeats']<3,
                  reference=known['files']['reference/xas-k.json'],inputHash=digest(request),
                  policy=known['files']['benchmark/experiment.json'],origin=parent,
                  branches=branches,schedule=schedule,moduleLimitSec=LIMIT,
                  budgetSec=len(schedule)*len(MODULES)*LIMIT,
                  total=len(schedule)*len(MODULES), tolerance=TOL)
    return dict(**frozen,hash=digest(frozen))


def run(request, folder, home=ROOT, progress=None, cancel=None):
    """Save immutable receipts first. Failures stay available; a retry always gets a new folder."""
    frozen = plan(request)
    folder = Path(folder).resolve()
    folder.mkdir(exist_ok=True,parents=True)
    check(not any(folder.iterdir()), '作业目录非空，重试请新建目录。')
    write(folder/'request.json',request)
    write(folder/'plan.json',frozen)
    try:
        env,trials = execute(frozen,folder,home,progress,cancel)
        report = evaluate(request,frozen,env,trials)
        write(folder/'report.json',report)
        return report
    except BaseException as exc:
        write(folder/'failure.json', dict(state='cancelled' if isinstance(exc,(InterruptedError,KeyboardInterrupt)) else 'failed',
              message=str(exc)[:300],plan=frozen['hash'],
              completed=len(list(folder.glob('*/*/*/trial.json')))))
        raise


def finite(value):
    return type(value) in (int,float) and math.isfinite(value)


def validate_environment(env, frozen):
    keys(env,'os cpu python threads binaries worker batch started','运行环境')
    check(type(env['batch']) is str and re.fullmatch('[0-9a-f]{32}',env['batch']) and
          type(env['started']) is str and re.fullmatch(r'[0-9T:.+-]{24,35}',env['started']), '批次或时间缺失。')
    check(all(printable(env[k],160) for k in ('os','cpu','python')), '缺失硬件或解释器。')
    check(env['threads']==THREADS, '线程条件不符。')
    check(env['worker']==sha(ROOT/'tools/branch_runner.py'), '执行程序摘要不匹配。')
    binaries = env['binaries']
    expected = {entry for v in frozen['branches'] for entry in programs(v['components']).values()}
    check(type(binaries) is dict and binaries.keys()==expected and
          all(type(t) is str and HEX.fullmatch(t) for t in binaries.values()), '模块缺失或版本摘要无效。')
    check(len(set(binaries.values()))==len(expected), '两个模块不应指向同一个程序。')
    registered = read(ROOT/'reference/runner.json')
    return all(registered['binaries'].get(k)==v for k,v in binaries.items())


def normalized(raw, edge):
    """The first and fourth native FEFF columns are absolute eV and mu. Never extrapolate."""
    check(type(raw) is list and 30<=len(raw)<=10000 and
          all(type(p) is list and len(p)==2 and all(finite(x) and abs(x)<1e9 for x in p) for p in raw),
          '能量、截面损坏或支持不足。')
    es = [p[0] for p in raw]
    check(all(a<b for a,b in zip(es,es[1:])) and es[0]<=edge+10 and es[-1]>=edge+40,
          '原生能轴必须严格递增并覆盖完整窗口。')
    def interpolate(e):
        i = max(1,bisect.bisect_left(es,e))
        (x0,y0),(x1,y1) = raw[i-1:i+1]
        return y0+(e-x0)*(y1-y0)/(x1-x0)
    y = [interpolate(edge+10+j*.25) for j in range(121)]
    scale = (math.fsum(y[1:-1])+(y[0]+y[-1])/2)/120
    check(math.isfinite(scale) and scale>0 and min(y)>=0, '绝对截面应非负，且具有正的积分。')
    return [v/scale for v in y]


def validate_trial(trial, item, job, edge):
    keys(trial,'repeat role system wall stages raw input xmu log flags schurCalls scf','逐次记录')
    check(canonical({k:trial[k] for k in job})==canonical(job), '执行次序、轮次、分支或材料不符。')
    check(trial['input']==item['inputs'][job['system']] and
          all(type(trial[k]) is str and HEX.fullmatch(trial[k]) for k in ('xmu','log')),
          '输入、输出或日志摘要不符。')
    stages = trial['stages']
    keys(stages,' '.join(MODULES),'模块记录')
    for t in stages.values():
        keys(t,'seconds memoryMiB','模块用时或内存')
        check(finite(t['seconds']) and 0<t['seconds']<=LIMIT+1 and finite(t['memoryMiB'])
              and 0<t['memoryMiB']<1e8,'用时或内存无效。')
    check(finite(trial['wall']) and 0<=trial['wall']-math.fsum(t['seconds'] for t in stages.values())<.25,
          '总时钟与模块记录不一致。')
    parts = item['components']
    check(type(trial['flags']) is list and len(trial['flags'])<16 and
          all(type(v) is str and re.fullmatch('IEEE_[A-Z_]{1,40}',v) for v in trial['flags']),
          '浮点标记无效。')
    check(type(trial['schurCalls']) is int and 0<=trial['schurCalls']<=10000 and
          bool(trial['schurCalls'])==(parts['response']=='schur'), 'Schur 调用记录与求解器不一致。')
    scf = trial['scf']
    check(type(scf) is list and len(scf)<=35 and bool(scf)==(parts['potential']=='scf') and
          all(finite(v) and v>=0 for v in scf),'自洽记录与电子势不一致。')
    return normalized(trial['raw'],edge)


def centroid(y):
    weights = [v*(.5 if j in (0,120) else 1.) for j,v in enumerate(y)]
    return math.fsum((10+j/4)*v for j,v in enumerate(weights))/math.fsum(weights)


def compare_scans(y, scans):
    errors = {s['id']:mean(abs(a-b) for a,b in zip(y,s['mu'])) for s in scans}
    flat = {s['id']:mean(abs(1-v) for v in s['mu']) for s in scans}
    return dict(error=mean(errors.values()),scanErrors=errors,flat=mean(flat.values()),
                flatWins=sum(flat[k]<=v for k,v in errors.items()),
                centroidError=mean(abs(centroid(y)-centroid(s['mu'])) for s in scans))


def summary(rows):
    result = {}
    for metric in ('seconds','memoryMiB','error'):
        values = [r[metric] for r in rows]
        result[metric] = median(values)
        result[metric+'Range'] = [min(values),max(values)]
    return dict(**result,trials=rows)


def interaction(runs, scope):
    series = [run['stats'][scope]['trials'] for run in runs]
    rows = []
    for base,a,b,ab in zip(*series):
        rows.append({k:ab[k]-a[k]-b[k]+base[k] for k in ('error','seconds','memoryMiB')})
    return summary(rows)


def assemble(item, scored, references, anchor):
    stats = {}
    for system,scans in references.items():
        trials = scored[system]
        rows = [dict(seconds=t['wall'], memoryMiB=max(d['memoryMiB'] for d in t['stages'].values()),
                     error=compare_scans(y,scans)['error']) for t,y in trials]
        # Repeats are runtime measurements, not additional experiments.
        y = trials[0][1]
        repeat_delta = max(abs(a-b) for _,other in trials for a,b in zip(y,other))
        scans_result = compare_scans(y,scans)
        reported = summary(rows)
        reported.update(scans_result)
        reported.update(mu=y,repeatDelta=repeat_delta,stages={name:median(t['stages'][name]['seconds']
                        for t,_ in trials) for name in MODULES})
        reported['anchorDelta'] = (max(abs(a-b) for a,b in zip(y,anchor['systems'][system]['mu']))
                                   if anchor else None)
        stats[system] = reported
    paired = [dict(error=mean(v['error'] for v in values), seconds=math.fsum(v['seconds'] for v in values),
                   memoryMiB=max(v['memoryMiB'] for v in values))
              for values in zip(*(s['trials'] for s in stats.values()))]
    aggregate = summary(paired)
    aggregate.update({metric:mean(s[metric] for s in stats.values())
                      for metric in ('error','flat','centroidError')})
    aggregate['flatWins'] = sum(s['flatWins'] for s in stats.values())
    stats['all']=aggregate
    return dict(role=item['role'],title=item['title'],components=item['components'],
                preset=item['preset'],hash=item['hash'],tags=item['tags'],stats=stats)


def comparison(runs, scopes):
    pairs = []
    for parent,child in itertools.combinations(runs,2):
        before = parent['components']
        after = child['components']
        changed = [k for k in OPTIONS if before[k]!=after[k]]
        if len(changed)!=1:
            continue
        deltas = {}
        for scope in scopes:
            a,b = parent['stats'][scope],child['stats'][scope]
            paired = [v['seconds']-u['seconds'] for u,v in zip(a['trials'],b['trials'])]
            deltas[scope] = dict(error=b['error']-a['error'],seconds=median(paired),
                                 secondsRange=[min(paired),max(paired)],times=paired,
                                 memoryMiB=b['memoryMiB']-a['memoryMiB'],
                                 centroidError=b['centroidError']-a['centroidError'])
        fixed = changed==['response']
        delta = (max(abs(a-b) for s in scopes if s!='all'
                     for a,b in zip(parent['stats'][s]['mu'],child['stats'][s]['mu'])) if fixed else None)
        pairs.append(dict(parent=parent['role'],child=child['role'],changed=changed[0],
                          fixedPhysics=fixed,maxDelta=delta,stats=deltas))
    return pairs


def decision(frozen,runs,pairs,issues,known_binaries):
    selected = frozen['systems']
    candidate = runs[-1]['stats']
    rows = [r['stats'][s] for r in runs for s in selected]
    checks = dict(repeats=max(r['repeatDelta'] for r in rows)<=TOL,
                  reference=all(r['anchorDelta'] is None or r['anchorDelta']<=TOL for r in rows),
                  kernels=all(p['maxDelta'] is None or p['maxDelta']<=TOL for p in pairs),
                  control=not candidate['all']['flatWins'],complete=not frozen['diagnostic'],
                  reviewedBinaries=known_binaries,noFlags=not issues)
    numerical = all(checks[k] for k in ('repeats','reference','kernels'))
    reasons = []
    if not numerical:
        reasons.append('重复、同版本对照或固定物理求解器的一致性超出容差。')
    if not checks['control']:
        reasons.append(f"恒定谱在 {candidate['all']['flatWins']} 条扫描上的误差不高于候选。")
    if frozen['diagnostic']:
        reasons.append('材料、扫描或计时轮次不全，仅作诊断。')
    if not known_binaries:
        reasons.append('本地二进制与参考批次不同，需核实实现。')
    if issues:
        reasons.append('有浮点警告，需复核中间量。')
    scientific = gate(read(ROOT/'benchmark/experiment.json'),selected)
    policy = admission(scientific,dict(closedLoop=True,ablation=len(runs)==4))
    reasons.append('开发集缺少独立实验、盲测与第三方复算。')
    speed = [p for p in pairs if p['fixedPhysics']]
    consistent = (len(speed)>0 and frozen['diagnostic'] is False and
                  all(max(p['stats']['all']['times'])<0 for p in speed))
    if speed and not consistent:
        reasons.append('尚无所有固定物理配对、完整三轮均加速的证据。')
    return dict(status='rejected' if not numerical or not checks['control'] else
                'diagnostic' if frozen['diagnostic'] else 'pending',
                reasons=reasons, checks=checks, flags=issues, numerical=numerical,
                fasterEveryRound=consistent, scientific=scientific,
                admitted=policy['admitted'],application=policy['production'])


def evaluate(request, frozen, env, trials):
    """Rescore native theory output against a trusted reference. Never read submitted scores."""
    known_binaries = validate_environment(env,frozen)
    ref = read(ROOT/'reference/xas-k.json')['systems']
    selected = frozen['systems']
    scans = {s:[x for x in ref[s]['scans'] if x['id'] in ids] for s,ids in selected.items()}
    nodes = {n['role']:n for n in frozen['branches']}
    check(type(trials) is list and len(trials)==len(frozen['schedule']), '缺少对照组或重复测量。')
    results = {role:{s:[] for s in selected} for role in nodes}
    flags = set()
    for job,trial in zip(frozen['schedule'],trials):
        role,s = job['role'],job['system']
        y = validate_trial(trial,nodes[role],job,ref[s]['edge'])
        flags.update(trial['flags'])
        results[role][s].append((trial,y))
    runs = []
    for role,node in nodes.items():
        path = ROOT/'submissions'/(node['preset']+'.json')
        runs.append(assemble(node,results[role],scans,read(path) if path.is_file() else None))
    scopes = [*selected,'all']
    effects = {s:interaction(runs,s) for s in scopes} if len(runs)==4 else None
    pairs = comparison(runs,scopes)
    report = dict(request=request,plan=frozen,environment=env,trials=trials,runs=runs,
                  interaction=effects,pairs=pairs,decision=decision(frozen,runs,pairs,sorted(flags),known_binaries))
    proof = digest(report)
    return dict(id='branch-'+proof[:20],proof=proof,**report)


def restore_numbers(trials):
    """Browser JSON turns 4.0 into 4. Recover only explicitly floating observations."""
    trials = deepcopy(trials)
    check(type(trials) is list, '缺少运行记录。')
    for trial in trials:
        check(type(trial) is dict, '运行记录格式错误。')
        if type(trial.get('wall')) is int:
            trial['wall'] = float(trial['wall'])
        if type(trial.get('stages')) is dict:
            for data in trial['stages'].values():
                if type(data) is dict:
                    for key in ('seconds','memoryMiB'):
                        if type(data.get(key)) is int:
                            data[key] = float(data[key])
        if type(trial.get('scf')) is list:
            trial['scf'] = [float(x) if type(x) is int else x for x in trial['scf']]
        if type(trial.get('raw')) is list:
            for row in trial['raw']:
                if type(row) is list:
                    row[:] = [float(x) if type(x) is int else x for x in row]
    return trials


def same_numbers(a,b):
    if type(a) is not type(b):
        return finite(a) and finite(b) and a==b
    if type(a) is list:
        return len(a)==len(b) and all(same_numbers(x,y) for x,y in zip(a,b))
    if type(a) is dict:
        return a.keys()==b.keys() and all(same_numbers(a[k],b[k]) for k in a)
    return a==b


def verify(report, folder=None):
    """Rebuild the complete result. Local archive verification also binds log and xmu hashes."""
    keys(report,'id proof request plan environment trials runs interaction pairs decision','投稿证据')
    request = report['request']
    frozen = plan(request)
    check(canonical(report['plan'])==canonical(frozen), '冻结条件、父版本或计算图不匹配。')
    expected = evaluate(request,frozen,report['environment'],restore_numbers(report['trials']))
    check(same_numbers(report,expected), '证据或判定与复算不符。')
    pins = read(STORE/'development.json')
    batch = report['environment']['batch']
    check(batch not in pins or pins[batch]==expected['proof'], '已存档开发批次的证据发生变化。')
    report = expected
    if folder is not None:
        folder = Path(folder)
        for name in ('plan','request','environment'):
            check(canonical(read(folder/(name+'.json')))==canonical(report[name]), '本地文件不匹配 '+name)
        nodes = {item['role']:item for item in frozen['branches']}
        for t in report['trials']:
            sub = folder/str(t['repeat'])/t['role']/t['system']
            check(canonical(read(sub/'trial.json'))==canonical(t), '本地运行记录不匹配。')
            actual = read_output(sub,t['system'],nodes[t['role']]['components'])
            check(all(canonical(t[k])==canonical(v) for k,v in actual.items()),'原始输出或日志与报告不符。')
    return expected


def restore(folder):
    """Re-score complete archives, without silently re-running any of the physics."""
    folder = Path(folder)
    frozen,request,env = [read(folder/(key+'.json')) for key in ('plan','request','environment')]
    check(canonical(frozen)==canonical(plan(request)), '本地计划与请求不符。')
    trials = [read(folder/str(job['repeat'])/job['role']/job['system']/'trial.json')
              for job in frozen['schedule']]
    return verify(evaluate(request,frozen,env,trials),folder)


def check_ancestry(report, by_id):
    seen = set()
    while 'parent' in report['request']:
        check(report['id'] not in seen, '分支祖先发生循环。')
        seen.add(report['id'])
        parent = report['request']['parent']
        check(parent['id'] in by_id, '未登记前代结果。')
        previous = by_id[parent['id']]
        ancestor = next((run for run in previous['runs'] if run['role']==parent['role']),None)
        check(ancestor and ancestor['hash']==parent['hash'] and
              ancestor['preset']==report['request']['base'], '继承组件或父版本摘要不符。')
        report = previous


def registry(store=STORE):
    ref,known = checked_reference()
    examples = [read(path) for path in sorted((store/'examples').glob('*.json'))]
    for request in examples:
        plan(request)
    records = {}
    seen = set()
    for path in sorted((store/'records').glob('*.json')):
        report = verify(read(path))
        check(path.stem==report['id'], '投稿文件名与内容不符。')
        check((ROOT/'research/people'/(report['request']['author']+'.json')).is_file(), '请先登记研究者。')
        key = digest(report['trials'])
        check(key not in seen,'重复使用同一份计算证据。')
        seen.add(key)
        records[path.stem]=report
    if store==STORE:
        pins = read(store/'development.json')
        batches = {r['environment']['batch']:r['proof'] for r in records.values()}
        check(len(batches)==len(records) and all(batches.get(k)==v for k,v in pins.items()),
              '开发批次缺失或重复。')
    for report in records.values():
        check_ancestry(report,records)
    systems = [dict(id=s,edge=values['edge'],element=values['element'],
                    scans=[{k:t[k] for k in ('id','station','date')} for t in values['scans']])
               for s,values in ref['systems'].items()]
    return dict(presets=presets(known),systems=systems,examples=examples,records=list(records.values()),
                tracks=TRACKS,options=OPTIONS,implementations=EXTENSIONS)


def submit(report, author, folder, store=STORE):
    check(folder is not None, '提交需要原始运行目录。')
    report = verify(report,folder)
    check(report['request']['author']==author and (ROOT/'research/people'/(author+'.json')).is_file(),
          '作者与登记记录不符。')
    records = registry(store)['records']
    check_ancestry(report,{r['id']:r for r in records})
    check(not any(digest(report['trials'])==digest(r['trials']) for r in records), '该批次已投稿。')
    path = store/'records'/(report['id']+'.json')
    path.parent.mkdir(exist_ok=True,parents=True)
    write(path,report)
    return path


def fork(report, role, author, patch, hypothesis, title, agent='human'):
    """Recompute the inherited branch as the next parent, preserving its exact ancestry."""
    report = verify(report)
    parent = next((n for n in report['runs'][1:] if n['role']==role),None)
    check(parent, '请选择已完成的子分支。')
    request = dict(report['request'],author=author,agent=agent,base=parent['preset'],
                   title=title,hypothesis=hypothesis,changes=patch,track='physics',
                   parent=dict(id=report['id'],role=role,hash=parent['hash']))
    plan(request)
    return request


def matches(system=None, track=None, base=None, component=None):
    ref,known = checked_reference()
    check(not system or system in ref['systems'], '材料没有公开的可执行任务。')
    check(not track or track in TRACKS, '未登记的赛道。')
    check(not component or any(component in values for values in OPTIONS.values()), '未登记的组件。')
    candidates = presets(known)
    if base:
        parent = next((entry for entry in candidates if entry['id']==base),None)
        check(parent, '未知父版本。')
        root = parent['components']
        def compatible(entry):
            changed = [k for k,v in entry['components'].items() if root[k]!=v]
            if len(changed)!=1:
                return False
            if track in ('implementation','solver') and changed!=['response']:
                return False
            if track=='implementation' and not (algorithm(root['response'])==algorithm(entry['components']['response'])!='other'):
                return False
            return True
        candidates = [e for e in candidates if compatible(e)]
    return [dict(**entry,systems=[system] if system else list(ref['systems']),
                 task='xas-k',observable=read(ROOT/'tasks/xas-k.json')['observable'])
            for entry in candidates if not component or component in entry['components'].values()]


def load_report(path):
    path = Path(path)
    return read(path/'report.json' if path.is_dir() else path)


def cli():
    parser = argparse.ArgumentParser(description='重建 FEFF 架构、计算可复算的对照或提交结果。')
    sub = parser.add_subparsers(dest='action',required=True)
    sub.add_parser('list')
    pin = sub.add_parser('pin')
    pin.add_argument('component')
    pin.add_argument('--home',type=Path,default=ROOT)
    match = sub.add_parser('match')
    match.add_argument('--system')
    match.add_argument('--component')
    match.add_argument('--base')
    match.add_argument('--track',choices=TRACKS)
    for name in ('plan','run','verify','replay','submit','fork','restore'):
        cmd = sub.add_parser(name)
        cmd.add_argument('target',type=Path)
        if name in ('run','replay'):
            cmd.add_argument('--out',type=Path,required=True)
            cmd.add_argument('--home',type=Path,default=ROOT)
        if name in ('fork','submit'):
            cmd.add_argument('--author',required=True)
        if name=='fork':
            cmd.add_argument('--agent',default='human')
            cmd.add_argument('--role',choices=['a','b','ab'],required=True)
            cmd.add_argument('--change',action='append',required=True,help='示例 potential=scf')
            cmd.add_argument('--title',required=True)
            cmd.add_argument('--hypothesis',required=True)
        if name in ('verify','submit'):
            cmd.add_argument('--archive',type=Path)
    args = parser.parse_args()
    if args.action=='pin':
        check(args.component in EXTENSIONS, '新组件尚未登记。')
        return local_pin(EXTENSIONS[args.component],args.home)
    if args.action=='list':
        return registry()
    if args.action=='match':
        return matches(args.system,args.track,args.base,args.component)
    if args.action=='plan':
        return plan(read(args.target))
    if args.action=='restore':
        return restore(args.target)
    if args.action in ('run','replay'):
        if args.action=='replay':
            old = verify(load_report(args.target))
            request = old['request']
        else:
            request = read(args.target)
        report = run(request,args.out,args.home,
                     lambda d:print(canonical(d),file=sys.stderr,flush=True) if d['stage']=='rdinp' else None)
        verify(report,args.out)
        result = dict(id=report['id'],path=str(args.out/'report.json'),decision=report['decision'])
        if args.action=='replay':
            values = [abs(x-y) for a,b in zip(old['runs'],report['runs'])
                      for s in request['systems'] for x,y in zip(a['stats'][s]['mu'],b['stats'][s]['mu'])]
            result.update(replayed=old['id'],maxDelta=max(values),matched=max(values)<=TOL,
                          sameBinaries=old['environment']['binaries']==report['environment']['binaries'])
        return result
    report = load_report(args.target)
    if args.action=='fork':
        patches = []
        for text in args.change:
            key,sep,value = text.partition('=')
            check(sep,'使用 组件=实现 指定替换。')
            patches.append({key:value})
        return fork(report,args.role,args.author,patches,args.hypothesis,args.title,args.agent)
    archive = args.archive or (args.target if args.target.is_dir() else None)
    if args.action=='submit':
        archive = archive or args.target.parent
        target = submit(report,args.author,archive)
        return dict(id=report['id'],path=str(target.relative_to(ROOT)),review='unreviewed')
    verify(report,archive)
    return dict(id=report['id'],decision=report['decision'],
                check='local-archive' if archive else 'portable-replay')


if __name__=='__main__':
    try:
        print(json.dumps(cli(),ensure_ascii=False,allow_nan=False,indent=2))
    except (ValueError,KeyError,OSError,TypeError,OverflowError) as exc:
        print(json.dumps(dict(error=str(exc)),ensure_ascii=False),file=sys.stderr)
        raise SystemExit(2)
