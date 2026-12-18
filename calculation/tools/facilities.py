"""Read explicit XDI facility names. Never infer a light source from a data provider."""
from itertools import combinations
from collections import Counter,defaultdict
from pathlib import Path
import re
import numpy as np
from ofp import require,digest
from project_check import normalize
from atlas_data import db,filehash,orjson

def run(root,files):
    cases=defaultdict(list)
    counts=Counter();fileset=[]
    with db(root,'catalog') as c:
        for material,absorber,edge,raw in c.execute("""select material,absorber,edge,detail from pairs
                where json_extract(detail,'$.split')='train' order by id"""):
            p=(root/orjson.loads(raw)['record_dir']/'experiment.xdi').resolve()
            require(p.is_relative_to(root),'source path')
            if not p.is_file():counts['absent']+=1;continue
            fileset.append(filehash(p))
            header={k.lower():v.strip() for k,v in re.findall(r'^# ([\w.]+): (.+)$',p.read_text(errors='replace'),re.M)}
            name=header.get('facility.name')
            if not name:counts['facility']+=1;continue
            if (edge!='K' or header.get('column.1')!='energy eV' or header.get('column.2')!='mu'
                    or header.get('beamline.scan_mode')!='Transmission' or not header.get('element.edge_energy')):
                counts['condition']+=1;continue
            e0=float(header['element.edge_energy'].split()[0])
            data=np.loadtxt(p,usecols=(0,1))
            data=data[np.isfinite(data).all(axis=1)]
            x,ix=np.unique(data[:,0],return_index=True)
            if x[0]>e0-75 or x[-1]<e0+90:counts['coverage']+=1;continue
            try:y=np.array(normalize(data[ix].tolist(),e0,True))
            except ValueError:counts['scale']+=1;continue
            key=(material,absorber,e0)
            cases[key].append((name,header.get('beamline.name'),y))
            counts['used']+=1
    files['tools/project_check.py']=filehash(Path(__file__).with_name('project_check.py'))
    files['xdi-set']=digest(fileset)
    groups=defaultdict(dict);duplicate=0
    for key,scans in cases.items():
        for (fa,ba,x),(fb,bb,y) in combinations(scans,2):
            if np.allclose(x,y,atol=1e-10,rtol=0):duplicate+=1;continue
            category='同光源' if fa==fb else '跨光源'
            err=float(np.mean(abs(x-y)))
            groups[category].setdefault(key,[]).append(err)
            if fa==fb and ba and ba==bb:groups['同线站'].setdefault(key,[]).append(err)
    def row(label,g):
        vals=[np.median(t) for t in g.values()]
        return [label,len(vals),sum(map(len,g.values())),round(float(np.median(vals)),6),
                round(float(np.quantile(vals,.9)),6)]
    rows=[row(k,groups[k]) for k in ['同光源','跨光源','同线站'] if groups[k]]
    both=sorted(set(groups['同光源'])&set(groups['跨光源']))
    matched=[[i+1,*[round(float(np.median(groups[k][key])),6) for k in ('同光源','跨光源')]] for i,key in enumerate(both)]
    require(sum(counts.values())==752 and len(rows)>=2,'incomplete source audit')
    tables=[dict(title='固定能量窗口 · 组合等权',headers=['范围','组合','谱对','中位 MAE','P90'],rows=rows),
            dict(title='训练组筛选 · 每条记录只计一次',headers=['未找到 XDI','未注明光源','测量条件不符','能量覆盖不足','归一化失败','合格扫描'],
                 rows=[[counts[k] for k in ('absent','facility','condition','coverage','scale','used')]])]
    if matched:tables.append(dict(title='同时具备同光源和跨光源复测的组合',headers=['组合序号','同光源 MAE','跨光源 MAE'],rows=matched))
    return dict(finding=f"从 752 条训练记录中筛出 {counts['used']} 条可比透射扫描。同光源组的中位 MAE 为 {rows[0][3]}，跨光源为 {rows[1][3]}。只有 {len(both)} 组同时覆盖两种条件。",
        limits=f'同材料标签、同吸收元素及标称能量，未确认同一实物和批次。排除 {duplicate} 对近乎相同的归一谱。组间构成不同，不能直接把差额归因于光源。',
        next='安排同一块标准样连同参考箔在多个线站重复测量，保留测量日期、温度与厚度。',tables=tables)
