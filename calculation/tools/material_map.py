"""Training-only retrieval, repeatability and signed residual map. No spectra in output."""
from collections import defaultdict
from itertools import combinations
import numpy as np
from atlas_data import db
from ofp import require

BANDS = [-3, 0, 3, 6, 12, 20, 30]


def score(obs, pred, meta):
    groups = defaultdict(list)
    for i, row in enumerate(meta):
        groups[row[:3]].append(i)
    require(obs.shape == pred.shape == (len(meta), 133), 'expected paired grids')
    require(np.isfinite(obs).all() and np.isfinite(pred).all(), 'nonfinite')
    values = defaultdict(list)
    data = []
    x = np.arange(133)*.25-3
    def val(v):
        return round(float(v), 6)
    for (mat, el, edge), ix in sorted(groups.items()):
        formula = sorted(set(meta[i][3] for i in ix))
        by = defaultdict(list)
        for i, j in combinations(ix, 2):
            if not np.array_equal(obs[i],obs[j]):
                by[meta[i][4] == meta[j][4]].append(np.abs(obs[i]-obs[j]).mean())
        def repeats(key):
            a = by[key]
            return [len(a), val(np.median(a)) if a else None]
        residual = pred[ix]-obs[ix]
        mae = np.abs(residual).mean()
        flat = np.abs(obs[ix]-1).mean()
        others = [(m,j) for (m,a,e),j in groups.items() if el==a and edge==e and mat!=m]
        def distances(j):
            return np.abs(obs[ix,None,:]-pred[None,j,:]).mean(axis=(1,2))
        own = distances(ix)
        # A paired row can differ from its group prototype (two Fe2O3 spectra).
        # For retrieval use all candidate rows even for the designated material.
        variants=len(np.unique(pred[ix],axis=0))
        hit = margin = None
        near = ''
        if others:
            errors = np.column_stack([own]+[distances(j) for m,j in others])
            tied = np.abs(errors-errors.min(axis=1,keepdims=True))<=1e-10
            hit = (tied[:,0]/tied.sum(axis=1)).mean()
            margin = (errors[:,1:].min(axis=1)-own).mean()
            near = meta[others[int(errors[:,1:].mean(axis=0).argmin())][1][0]][3]
            values[mat].append([hit, 1/errors.shape[1], flat-mae])
        bands = [val(residual[:,(x>=a)&((x<b)|((x==b)&(b==30)))].mean())
                 for a,b in zip(BANDS,BANDS[1:])]
        data.append(dict(name=' / '.join(formula), element=el, edge=edge, count=len(ix),
                         confirmed=sum(meta[i][5]=='A_confirmed' for i in ix),
                         mae=val(mae), variants=variants, flat=val(flat), bands=bands, same=repeats(True),
                         cross=repeats(False), candidates=1+len(others), near=near,
                         hit=None if hit is None else val(hit),
                         margin=None if margin is None else val(margin)))
    # Every material has equal weight, even when it contributes several absorption edges.
    sample=np.array([np.mean(v,axis=0) for v in values.values()])
    require(len(sample)>0,'no alternative candidates')
    index=np.random.default_rng(1669).integers(len(sample), size=(3000,len(sample)))
    metrics=np.stack([sample[:,0]-sample[:,1], sample[:,2]],axis=1)
    low, high=np.quantile(metrics[index].mean(axis=1),[.025,.975],axis=0)
    h, random, _=sample.mean(axis=0)
    return dict(finding=f'{len(sample)} 种材料中，首选命中率 {h:.1%}，随机期望 {random:.1%}。'
                        f'平直线误差减配对误差为 {metrics[:,1].mean():+.5f}。',
                limits='已按各自首峰平移。只在训练组检索已收录候选，材料编号与结构真值不能等同。来源不能代表同一样品或同一线站。',
                next='在同一批独立确定结构的标准样上，用未经逐谱平移的原始能量轴做留出验证。',
                tables=[dict(title='候选数至少为二 · 按材料等权重采样 3,000 次',
                             headers=['指标','材料数','均值','95% 下界','95% 上界'],
                             rows=[[k,len(sample),val(metrics[:,i].mean()),val(low[i]),val(high[i])]
                                   for i,k in enumerate(['命中率减随机','恒定谱 MAE 减配对 MAE'])])],
                hit=val(h), random=val(random), materials=data, bands=BANDS)


def run(root):
    with db(root,'catalog') as c:
        labels={k:tuple(row) for k,*row in c.execute(
            """select id,material,absorber,edge,formula,source,confidence from pairs
            where json_extract(detail,'$.split')='train'""")}
    with np.load(root/'outputs/high_confidence_pairs/paired.npz',allow_pickle=False) as d:
        subset=d['split']=='train'
        ids=d['sample_id'][subset]
        require(len(labels)==len(ids) and set(labels)==set(ids),'train split mismatch')
        return score(d['experiment'][subset].astype(float),d['simulation'][subset].astype(float),
                     [labels[i] for i in ids])
