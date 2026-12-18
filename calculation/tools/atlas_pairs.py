"""Matched versus mismatched spectra; the validation/test intensities are never used to fit or score."""
from collections import Counter,defaultdict
from itertools import combinations
from pathlib import Path
import numpy as np
from ofp import require,digest,read
import atlas_data as atlas

def inventory(root,work,files):
    p=work/'coverage.json'
    info=read(p) if p.exists() else {}
    if (info.get('script')!=atlas.filehash(Path(atlas.__file__)) or info.get('indices')!=atlas.key(root)
        or info.get('journal')!=atlas.filehash(work/'inventory.jsonl.gz')
        or info.get('support')!=atlas.filehash(work/'support.json')):
        import contextlib,sys
        with contextlib.redirect_stdout(sys.stderr):
            info=atlas.inventory(root,work)
    files.update({'index/'+k:v for k,v in info['indices'].items()})
    files.update({'inventory':info['journal'],'support':info['support']})
    return info

def mae(a,b):return np.abs(a-b).mean(axis=-1)
def value(x):return round(float(x),5)

def pairs(root,work,ctx,files):
    path=root/'outputs/high_confidence_pairs/paired.npz'
    files['pairs']=atlas.filehash(path)
    with atlas.db(root,'catalog') as c:
        rows={r[0]:r[1:] for r in c.execute("""select id,material,absorber,edge,confidence,
              json_extract(detail,'$.split'),json_extract(detail,'$.alignment_method') from pairs""")}
    with atlas.db(root,'physics') as c: sites={(m,el) for m,el,_ in c.execute('select * from sites')}
    with np.load(path,allow_pickle=False) as data:
        ids=list(data['sample_id'])
        require(len(ids)==len(rows) and set(rows)==set(ids),'pair matrix identity mismatch')
        rec=[rows[i] for i in ids]
        mat,el,edge,conf,split,align=map(np.array,zip(*rec))
        require(np.array_equal(split,data['split']) and np.array_equal(mat,data['material_id'])
                and set(align)=={'first_prominent_peak'},'pair mismatch')
        obs=data['experiment'].astype(float)
        sim=data['simulation'].astype(float)
        source=data['source']
    require(obs.shape==sim.shape==(len(mat),133) and np.isfinite(obs).all() and np.isfinite(sim).all(),'grid')
    coverage=[];fingerprints=[]
    tags=['train','validation','test']
    for name,group in zip(['训练','验证','测试'],tags):
        keep=split==group
        coverage.append([name,int(keep.sum()),len(set(mat[keep])),int((conf[keep]=='A_confirmed').sum()),
                         sum((a,b) in sites for a,b in zip(mat[keep],el[keep]))])
        fingerprints.append([set(mat[keep]),{r.tobytes() for r in obs[keep]},{r.tobytes() for r in sim[keep]}])
    overlap=[sum(len(x[k]&y[k]) for x,y in combinations(fingerprints,2)) for k in range(3)]
    require(overlap[0]==0,'material crossover')
    keep=split=='train'
    obs,sim,mat,el,edge,source=[a[keep] for a in (obs,sim,mat,el,edge,source)]
    ctx['training']=obs
    err=mae(obs,sim)
    flat=mae(obs,1.)
    scans=defaultdict(list)
    for i,key in enumerate(zip(mat,el,edge)):scans[key].append(i)
    def macro(values):return float(np.mean([np.mean(values[ix]) for ix in scans.values()]))
    # Each other material contributes once to the same-element, same-edge mismatch control.
    groups=[]
    for (m,a,e),indices in scans.items():
        others=[j for (mm,aa,ee),j in scans.items() if m!=mm and (a,e)==(aa,ee)]
        if not others:continue
        mismatched=[np.mean(mae(obs[indices,None,:],sim[None,j,:])) for j in others]
        groups.append((m,err[indices].mean(),flat[indices].mean(),np.mean(mismatched)))
    # Resample entire material IDs, preserving all associated edges.
    bucket=defaultdict(list)
    for m,x,y,z in groups:bucket[m].append([x,y,z])
    values=np.array([np.mean(b,axis=0) for b in bucket.values()])
    rng=np.random.default_rng(1669)
    delta=values[:,2]-values[:,0]
    lo,hi=np.quantile(delta[rng.integers(0,len(values),(3000,len(values)))].mean(axis=1),[.025,.975])
    repeat=defaultdict(list)
    for indices in scans.values():
        by=defaultdict(list)
        for i,j in combinations(indices,2):
            if np.array_equal(obs[i],obs[j]):continue
            by['同来源' if source[i]==source[j] else '跨来源'].append(mae(obs[i],obs[j]))
        for k,arr in by.items():repeat[k].append(np.median(arr))
    curves=[]
    for e in ['全部',*sorted(set(edge))]:
        use=np.ones(len(edge),bool) if e=='全部' else edge==e
        # Plot signed error after averaging repeat scans within the material/element/edge unit.
        diffs=np.array([(sim[ix]-obs[ix]).mean(axis=0) for ix in scans.values() if use[ix[0]]])
        curves.append(dict(label=str(e),count=len(diffs),lines=np.quantile(diffs,[.25,.5,.75],axis=0).round(5).tolist()))
    return dict(coverage=coverage,overlap=overlap,curves=curves,repeats=[[k,len(v),value(np.median(v)),value(np.quantile(v,.9))] for k,v in sorted(repeat.items())],
                n=len(values),means=list(map(value,values.mean(axis=0))),ci=[value(lo),value(hi)],delta=value(delta.mean()),
                all=[len(scans),value(macro(err)),value(macro(flat))],training=len(obs))

def reverse(clean):
    # Synthetic transmission experiment only. Optical depth offset makes intensity positive.
    n=clean.shape[1]
    x=np.arange(n)*.25
    kernel=np.exp(-.5*((x[:,None]-x)/.55)**2)
    kernel/=kernel.sum(axis=1,keepdims=True)
    d=np.diff(np.eye(n),n=2,axis=0)
    signal=clean@kernel.T
    offset=np.maximum(.25,.25-clean.min(axis=1,keepdims=True))
    rng=np.random.default_rng(913)
    rows=[]
    for exposure in [10000,100000]:
        incident=rng.poisson(exposure,clean.shape)
        transmitted=rng.poisson(exposure*np.exp(-signal-offset))
        observed=np.log((incident+.5)/(transmitted+.5))-offset
        raw=mae(observed,clean)
        for penalty in [.000001,.2]:
            op=np.linalg.solve(kernel.T@kernel+penalty*d.T@d,kernel.T)
            result=observed@op.T
            post=mae(result,clean)
            rows.append([exposure,'弱约束' if penalty<.01 else '二阶平滑',value(raw.mean()),value(post.mean()),int((post<raw).sum()),value(np.quantile(post,.9))])
    return rows

def report(work,ctx,res):
    a=ctx['inventory'];c=a['counts'];v=a['views']
    support=read(work/'support.json')
    groups=defaultdict(lambda:[0,0])
    for key,(n,_,_) in support.items():
        el,edge,kind=key.split('|')
        groups[el+'|'+edge][int(kind=='simulation')]+=n
    tab=lambda title,headers,rows:dict(title=title,headers=headers,rows=rows)
    return dict(finding=f"在 {res['n']} 个能构造错配对照的训练材料上，配对谱 MAE {res['means'][0]}，同元素同边错配 {res['means'][2]}，恒定谱 {res['means'][1]}。",
        limits='首峰已分别平移，不能评价绝对边位。相同材料标识不保证同一实物。验证和测试仅核对覆盖与重复，逆问题仅为模拟观测。',
        next='优先从同一实物、原始通道、能量校准和独立结构证据齐全的样品开始盲测。',
        profiles=res['curves'],coverage=[[k,*g] for k,g in sorted(groups.items())],
        tables=[tab('分组与留出',['分组','配对','材料','A 类','有结构描述'],res['coverage']),
                tab('组间完全相同的记录 · 三组两两交集计数',['材料','实验数组','理论数组'],[res['overlap']]),
                tab('同元素同边错配误差减配对误差',['材料','差值','95% 下界','95% 上界'],[[res['n'],res['delta'],*res['ci']]]),
                tab('全部训练组 · 材料、元素和边组合等权',['组合','配对 MAE','恒定谱 MAE'],[res['all']]),
                tab('相同材料标识的重复实验 · 组内两两差异的中位数',['来源','组合','组间中位 MAE','组间 P90'],res['repeats']),
                tab('模拟透射计数反演 · 训练谱逐条检验',['入射期望','逆解','观测 MAE','逆解 MAE','改善条数','逆解 P90'],reverse(ctx['training'])),
                tab('逐条覆盖 · 不同视图不可累加',['来源','记录','读取数值','有效数值点','曲线待核或缺失'],[[label,c[k]['rows'],c[k]['read'],c[k]['finite_points'],c[k].get('review',0)+c[k].get('missing',0)] for k,label in [('catalog','主目录'),('mp','MP'),('variants','附加版本'),('frozen','冻结实验视图')]]),
                tab('附属索引与原子数据',['数据集','候选链接','配对视图行','版本索引','原子','轨道','局域环境'],[[v['datasets'],v['candidate_links'],v['pair_views'],v['variants'],a['atoms'],a['subshells'],a['geometries']]])])
