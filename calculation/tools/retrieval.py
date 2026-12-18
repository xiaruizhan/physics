"""Cross-source, closed-set retrieval of material labels. Development partition only."""
from collections import defaultdict,Counter
import numpy as np
from atlas_data import db,filehash
from ofp import require

def rank(q,refs,label):
    distances=np.mean(abs(q-refs),axis=1)
    ties=np.flatnonzero(np.isclose(distances,distances.min(),rtol=1e-10,atol=1e-12))
    correct=len(ties)==1 and ties[0]==label
    return int(correct),int(len(ties)!=1)

def run(root,files):
    path=root/'outputs/high_confidence_pairs/paired.npz'
    require(filehash(path)==files['pairs'],'changed pool')
    with db(root,'catalog') as c:
        keys={k:(m,a,e) for k,m,a,e in c.execute('select id,material,absorber,edge from pairs')}
    with np.load(path) as data:
        ix=data['split']=='train'
        ids=list(data['sample_id'][ix])
        obs,calc=[data[k][ix].astype(float) for k in ('experiment','simulation')]
        src=data['source'][ix]
    groups=[keys[k] for k in ids]
    rows=[];reasons=Counter();passed=[]
    for i,(target,el,edge) in enumerate(groups):
        candidates=defaultdict(list)
        for j,(m,a,e) in enumerate(groups):
            if (el,edge)==(a,e) and src[j]!=src[i] and not np.array_equal(obs[i],obs[j]):
                candidates[m].append(j)
        if target not in candidates:reasons['unseen']+=1;continue
        if len(candidates)<2:reasons['one']+=1;continue
        label=list(candidates).index(target)
        result=[]
        for pool in (calc,obs):
            refs=np.stack([np.median(pool[indices],axis=0) for indices in candidates.values()])
            result.extend(rank(obs[i],refs,label))
        passed.append((target,src[i],len(candidates),*result))
    rng=np.random.default_rng(422)
    for group in ['全部',*sorted(set(src))]:
        take=[r for r in passed if group=='全部' or r[1]==group]
        if not take:continue
        rows.append([str(group),len(take),len(set(r[0] for r in take)),float(np.median([r[2] for r in take])),
                     *[round(float(np.mean([x(r) for r in take])),4) for x in (lambda r:1/r[2],lambda r:r[3],lambda r:r[5])]])
    require(len(passed)+sum(reasons.values())==len(ids),'incomplete coverage')
    bymat=defaultdict(list)
    for m,_,n,a,b,c,d in passed:bymat[m].append([1/n,a,c])
    values=np.array([np.mean(v,axis=0) for v in bymat.values()])
    delta=values[:,2]-values[:,1]
    lo,hi=np.quantile(delta[rng.integers(0,len(values),(3000,len(values)))].mean(axis=1),[.025,.975])
    return dict(finding=f"训练组 {len(ids)} 条查询中，{len(passed)} 条满足跨来源候选条件。理论谱首选命中 {rows[0][-2]:.1%}，实验谱 {rows[0][-1]:.1%}，均匀随机期望 {rows[0][-3]:.1%}。",
        limits='候选集已包含真标签，同来源和完全相同实验谱不参与检索。材料标签可能来自匹配选择。不能视为未知结构生成、盲样或仪器漂移量。',
        next='由独立结构表征建立候选库，加入库外材料并预注册拒识阈值。',tables=[
            dict(title='按查询等权 · 命中率取值 0 至 1',headers=['查询来源','查询','材料','候选中位数','随机期望','理论谱','实验谱'],rows=rows),
            dict(title='按材料等权 · 实验减理论使用材料重采样',headers=['随机期望','理论谱','实验谱','差值','95% 下界','95% 上界'],rows=[[round(float(t),5) for t in [*values.mean(0),delta.mean(),lo,hi]]]),
            dict(title='未覆盖与未决 · 并列计为未命中',headers=['缺同材料参照','仅一个候选','理论并列','实验并列'],rows=[[reasons['unseen'],reasons['one'],sum(r[4] for r in passed),sum(r[6] for r in passed)]])])
