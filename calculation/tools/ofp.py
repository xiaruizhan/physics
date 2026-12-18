"""Research graph registry, deterministic evaluation and CLI. No submitted code is imported."""
import argparse
import hashlib
import json
import math
from pathlib import Path
import re
import statistics
import sys
import time

ROOT=Path(__file__).resolve().parents[1]
REG=ROOT/'research'
mean,median=statistics.mean,statistics.median
OPS={
    'reference':('固定实验输入',[], 'scans'),
    'predictions':('读取已复算理论谱',['scans'],'predictions'),
    'controls':('负对照与逐谱检验',['scans','predictions'],'test'),
    'performance':('阶段耗时下界',['predictions'],'cost'),
    'report':('汇总研究证据',['test','cost'],'report'),
    'atlas':('只读目录与去重',[],'coverage'),
    'pairs':('配对残差与留出',['coverage'],'residuals'),
    'facilities':('同步辐射光源分组复测',['residuals'],'report'),
    'retrieval':('跨来源候选识别',['residuals'],'report'),
    'atlas-map':('同边检索与误差分解',['residuals'],'report'),
    'noise':('噪声与逆问题',['residuals'],'report'),
    'atoms':('原子径向密度',[],'density'),
    'potential':('三维局域势',['density'],'field'),
    'krylov':('投影响应与收敛',['field'],'report'),
    'pipeline':('端到端原型复算',['density'],'report'),
    'octant':('对称分块与全空间复验',['field'],'report'),
    'rebuild':('重构电子势迭代',[],'binary'),
    'scf':('自洽收敛与逐谱对照',['binary','scans'],'report')
}
PUBLIC={'reference','predictions','controls','performance','report'}
def require(ok,msg):
    if not ok: raise ValueError(msg)

def valid_id(s):
    return isinstance(s,str) and bool(re.fullmatch('[a-z0-9][a-z0-9-]{0,62}',s))

def read(path):
    return json.loads(Path(path).read_text(encoding='utf-8'))

def digest(data):
    return hashlib.sha256(json.dumps(data,ensure_ascii=False,sort_keys=True,allow_nan=False,separators=(',',':')).encode()).hexdigest()

def dump(obj):
    return json.dumps(obj,ensure_ascii=False,allow_nan=False,indent=2)+'\n'

def catalog(name,base=REG):
    entries={}
    for f in sorted((base/name).glob('*.json')):
        obj=read(f)
        require(valid_id(f.stem) and f.stem==obj['id'],'identifier mismatch')
        entries[f.stem]=obj
    return entries

def order(plan,people):
    require(set(plan)=={'id','version','author','title','hypothesis','tags','condition','access','budget','nodes'},'plan fields')
    require(valid_id(plan['id']) and plan['author'] in people and plan['version']==1,'plan identity')
    require(all(isinstance(plan[k],str) and plan[k].strip() for k in ('title','condition','hypothesis')),'missing hypothesis')
    require(type(plan['budget']) is int and 1<=plan['budget']<=7200,'budget')
    tags=plan['tags']
    require(set(tags)=={'algorithm','systems','observable'} and isinstance(tags['systems'],list) and tags['systems']
            and all(isinstance(s,str) and s.strip() for s in [tags['algorithm'],tags['observable'],*tags['systems']]),'three tags required')
    nodes=plan['nodes']
    require(isinstance(nodes,list) and 1<=len(nodes)<=32,'graph size')
    by={n['id']:n for n in nodes}
    require(len(nodes)==len(by) and all(valid_id(k) for k in by),'duplicate step')
    required=set()
    for n in nodes:
        require(set(n)=={'id','op','inputs'} and n['op'] in OPS and isinstance(n['inputs'],list),'unknown operation')
        required.update(n['inputs'])
    require(required<=by.keys(),'unknown input')
    sinks=by.keys()-required
    require(len(sinks)==1 and OPS[by[next(iter(sinks))]['op']][2]=='report','expected one final report')
    seen=set()
    path=[]
    def visit(key):
        if key in path:return
        require(key not in seen,'cyclic dependency')
        seen.add(key)
        n=by[key]
        for parent in n['inputs']:visit(parent)
        require([OPS[by[p]['op']][2] for p in n['inputs']]==OPS[n['op']][1],'incompatible input')
        path.append(key)
    visit(next(iter(sinks)))
    require(len(path)==len(nodes),'unconnected nodes')
    require(plan['access']==('public' if all(n['op'] in PUBLIC for n in nodes) else 'local'),'invalid access boundary')
    return [by[k] for k in path]

def seal(record):
    return digest({k:v for k,v in record.items() if k not in ('id','proof')})

def validate(r,p,people):
    require(set(r)=={'id','plan','planHash','author','status','agent','steps','files','output','proof','parent'},'unexpected record')
    require(r['status']=='unreviewed' and r['author']==p['author'] and r['plan']==p['id']
            and r['planHash']==digest(p) and isinstance(r['agent'],str) and bool(re.fullmatch('[a-zA-Z0-9._ -]{1,48}',r['agent'])),'record provenance')
    require(r['proof']==seal(r) and r['id']==p['id']+'-'+r['proof'][:10] and valid_id(r['id']),'modified evidence')
    require([s['id'] for s in r['steps']]==[n['id'] for n in order(p,people)],'incomplete execution')
    require(all(re.fullmatch('[a-f0-9]{64}',s['hash']) and 0<=s['seconds']<=p['budget'] for s in r['steps']),'step evidence')
    require(sum(s['seconds'] for s in r['steps'])<=p['budget']+.01,'time budget')
    require(r['files'] and all(re.fullmatch('[a-f0-9]{64}',v) for v in r['files'].values()),'source provenance')
    out=r['output']
    require(r['steps'][-1]['hash']==digest(out),'wrong result')
    require({'finding','limits','next','tables'}<=out.keys() and out['tables'] and all(isinstance(out[k],str) and out[k].strip() for k in ('finding','limits','next')),'missing evidence')
    for table in out['tables']:
        require(table['rows'] and all(len(row)==len(table['headers']) for row in table['rows']),'bad table')
    require(not re.search(r'(/Users/|/home/|\.sqlite|\.xdi\b|\.cif\b|canada:|file://|record_dir|[A-Z]:\\\\)',dump(r),re.I),'private path or specimen')
    return r

def approvals(base,people,records):
    reviews=catalog('reviews',base)
    done=set()
    for item in reviews.values():
        require(set(item)=={'id','reviewer','record','proof','evidence','artifact','decision','checks'},'review fields')
        record=records[item['record']]
        reviewer=item['reviewer']
        require(reviewer in people and reviewer!=record['author'] and item['proof']==record['proof'],'independent reviewer and matching evidence required')
        require(item['decision'] in ('accept','reject') and item['record'] not in done,'one adjudication per record')
        require(re.fullmatch('https://github.com/[a-zA-Z0-9._-]+/[a-zA-Z0-9._-]+/commit/[0-9a-f]{40}',item['evidence'])
                and re.fullmatch('[0-9a-f]{64}',item['artifact']) and item['artifact']!=record['proof'],'external verification artifact')
        checks=item['checks']
        require(set(checks)=={'replay','physics','experiment','performance','independence'} and all(type(v) is bool for v in checks.values()),'review evidence')
        require(item['decision']=='reject' or all(checks.values()),'incomplete review')
        done.add(item['record'])
    return reviews

def registry(base=REG):
    people,plans,records=[catalog(k,base) for k in ('people','plans','records')]
    for p in plans.values():order(p,people)
    seen=set()
    for r in records.values():
        p=plans[r['plan']]
        validate(r,p,people)
        k=(p['id'],digest(r['output']))
        require(k not in seen,'duplicate evidence')
        seen.add(k)
        ancestor=r
        chain=set()
        while ancestor['parent']:
            require(ancestor['parent'] in records and ancestor['id'] not in chain,'missing or cyclic parent')
            chain.add(ancestor['id'])
            ancestor=records[ancestor['parent']]
    return dict(people=people,plans=plans,records=records,reviews=approvals(base,people,records),ops={k:v[0] for k,v in OPS.items()})

def package(data):
    return {k:data[k] for k in ('reference','models')}

def evaluate(op,args,ctx):
    if op=='reference':
        return ctx['data']['reference']['systems']
    if op=='predictions':
        return ctx['data']['models']
    if op=='controls':
        ref,models=args
        def loss(a,b):return mean(abs(t-u) for t,u in zip(a,b,strict=True))
        def compare(m,y):return [loss(y,s['mu']) for s in ref[m]['scans']]
        flat={m:compare(m,[1.]*121) for m in ref}
        totals=[]
        for v in models:
            losses={m:compare(m,v['systems'][m]['mu']) for m in ref}
            wins=sum(a<b for m in ref for a,b in zip(losses[m],flat[m]))
            totals.append([v['variant'],*map(lambda m:round(mean(losses[m]),6),ref),round(mean(map(mean,losses.values())),6),wins])
        totals.insert(0,['水平线 μ=1',*[round(mean(y),6) for y in flat.values()],round(mean(map(mean,flat.values())),6),'—'])
        return {'title':'负对照 · MAE ↓','headers':['方案',*ref,'材料等权','胜过水平线的扫描数'],'rows':totals}
    if op=='performance':
        rows=[]
        for v in args[0]:
            runs=[sum(c['trials'][i]['wall'] for c in v['systems'].values()) for i in range(3)]
            def floor(keys):
                return round(median(t-sum(c['trials'][i]['stages'][k] for c in v['systems'].values() for k in keys) for i,t in enumerate(runs)),3)
            rows.append([v['variant'],round(median(runs),3),floor(['fms']),floor(['pot']),floor(['pot','fms'])])
        return dict(title='假定指定进程耗时归零 · 秒',headers=['方案','实测','去除 FMS','去除势','去除两者'],rows=rows)
    if op=='report':
        controls,cost=args
        best=min(t[3] for t in controls['rows'][1:])
        wins=sum(t[-1] for t in controls['rows'][1:])
        return dict(finding=f"恒定谱 MAE {controls['rows'][0][3]:.6f}，开发集最佳 {best:.6f}。全部方案逐扫描胜过恒定谱共 {wins} 次。",
                    limits='只复算已公开的窗口和阶段计时，恒定谱仅作负对照。逐阶段扣时为理想下界。没有独立盲测。',next='分离绝对能量参考和结构差分，先检查边区覆盖及自洽势成本。',tables=[controls,cost])
    return ctx['local'](op,args,ctx)

def execute(p,data,people,local=None,files=None,parent=None,agent='human'):
    steps=order(p,people)
    require(local is not None or p['access']=='public','local inputs required')
    ctx=dict(data=data,local=local)
    start=time.monotonic()
    values={}
    evidence=[]
    for n in steps:
        before=time.monotonic()
        out=evaluate(n['op'],[values[k] for k in n['inputs']],ctx)
        values[n['id']]=out
        evidence.append(dict(id=n['id'],hash=digest(out),seconds=round(time.monotonic()-before,5)))
        require(time.monotonic()-start<=p['budget'],'time budget')
    hashes={'tools/ofp.py':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'frozen':digest(package(data))}
    hashes.update(files or {})
    record=dict(plan=p['id'],planHash=digest(p),author=p['author'],agent=agent,status='unreviewed',
                parent=parent,steps=evidence,files=hashes,output=out)
    record['proof']=seal(record)
    record['id']=p['id']+'-'+record['proof'][:10]
    return validate(record,p,people)

def main():
    arg=argparse.ArgumentParser()
    arg.add_argument('action',choices=['list','plan','run','verify','submit','match','inspect'])
    arg.add_argument('target',nargs='?')
    arg.add_argument('--author')
    arg.add_argument('--algorithm')
    arg.add_argument('--system')
    arg.add_argument('--observable')
    arg.add_argument('--agent',default='human')
    arg.add_argument('--parent')
    arg.add_argument('--atlas',type=Path)
    arg.add_argument('--workspace',type=Path)
    a=arg.parse_args()
    d=registry()
    if a.action=='list':
        print(dump(d));return
    if a.action=='inspect':
        from project_check import inspect
        print(dump(inspect(read(a.target),read(ROOT/'dist/calculation/evaluation.json'))))
        return
    if a.action=='match':
        def eligible(p):
            tags=p['tags']
            return ((not a.target or a.target in [tags['algorithm'],tags['observable'],*tags['systems'],*[n['op'] for n in p['nodes']]])
                    and (not a.algorithm or a.algorithm==tags['algorithm'])
                    and (not a.system or a.system in tags['systems'])
                    and (not a.observable or a.observable==tags['observable']))
        print(dump([k for k,p in d['plans'].items() if eligible(p)]))
        return
    if a.action in ['submit','verify']:
        r=read(a.target)
        p=d['plans'][r['plan']]
        validate(r,p,d['people'])
        require(not r['parent'] or r['parent'] in d['records'],'parent not registered')
        require(r['files'].get('frozen')==digest(package(read(ROOT/'dist/calculation/evaluation.json'))),'snapshot mismatch')
        if p['access']=='public':
            data=read(ROOT/'dist/calculation/evaluation.json')
            replay=execute(p,data,d['people'])
            require(replay['output']==r['output'] and replay['files']['frozen']==r['files']['frozen'],'failed public replay')
        if a.action=='submit':
            require(a.author==r['author'],'wrong registered author')
            require(all(t['plan']!=r['plan'] or r['output']!=t['output'] for t in d['records'].values()),'duplicate evidence')
            target=REG/'records'/(r['id']+'.json')
            target.parent.mkdir(exist_ok=True)
            with target.open('x') as f:f.write(dump(r))
        print(dump(dict(id=r['id'],status=r['status'],action=a.action,
                        check='public-replay' if p['access']=='public' else 'metadata-only')));return
    plan=d['plans'][a.target]
    if a.action=='plan':
        print(dump(dict(plan=plan,sha256=digest(plan),order=[n['id'] for n in order(plan,d['people'])])));return
    require(a.author==plan['author'],'confirm research owner')
    require(not a.parent or a.parent in d['records'],'unknown parent')
    local=None
    files={}
    if plan['access']=='local':
        require(a.atlas and a.workspace,'specify --atlas and --workspace')
        from xas_study import runner
        local,files=runner(a.atlas.resolve(),a.workspace.resolve(),plan['id'])
    data=read(ROOT/'dist/calculation/evaluation.json')
    r=execute(plan,data,d['people'],local,files,a.parent,a.agent)
    directory=ROOT/'.local/receipts'
    directory.mkdir(exist_ok=True,parents=True)
    target=directory/(r['id']+'.json')
    target.write_text(dump(r))
    print(target.relative_to(ROOT))

if __name__=='__main__':
    main()
