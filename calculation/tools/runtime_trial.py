"""Warm process wall time to a pair of on-disk responses, including rebuilding the fields."""
import time,os,platform
from statistics import median
from pathlib import Path
import numpy as np
from ofp import dump,digest,require
import real_space as rs
from octant import restrict

def batch(kernel,root,filename,fold):
    start=time.perf_counter()
    atoms,fields=rs.atoms(root)
    n=40
    result={}
    stages={'atoms':time.perf_counter()-start}
    z=(np.linspace(0,40,161)+1.5j)/rs.EV
    for m in ['FeO','Pd']:
        t=time.perf_counter()
        h,v,b=rs.potentials(atoms,fields,m,n)
        u=v['中性芯激发']
        stages[m+'-fields']=time.perf_counter()-t
        t=time.perf_counter()
        k,w,src=restrict(n,h,u,b) if fold else (n,u,b[0])
        a,beta=rs.project(kernel,k,h,w,src,1536)
        result[m]=-rs.response(a,beta,z).imag/(np.pi*rs.EV)
        require(np.isfinite(result[m]).all() and np.min(result[m])>=0,'invalid projection')
        stages[m+'-project']=time.perf_counter()-t
    np.savez(filename,energy=z.real*rs.EV,**result)
    return dict(wall=time.perf_counter()-start,stages=stages)

def run(root,folder):
    kernel=rs.compile_kernel(folder)
    raw=[];curves={};errors=[];ratios=[]
    for i in range(6):
        trial=[None,None]
        for k in [i%2,1-i%2]:
            path=folder/('batch-%s-%s.npz'%(i,k))
            trial[k]=batch(kernel,root,path,k)
            with np.load(path) as data:
                curves[k]={m:data[m] for m in ['FeO','Pd']}
                trial[k]['signal']=digest({m:y.tolist() for m,y in curves[k].items()})
        for m in curves[0]:
            a,b=curves[0][m],curves[1][m]
            errors.append(float(np.max(abs(a-b))/max(a)))
        raw.append(trial)
        ratios.append(trial[0]['wall']/trial[1]['wall'])
    (folder/'timing.json').write_text(dump(raw))
    require(max(errors)<1e-8,'spectrum drift')
    stats=[]
    for k,label in enumerate(['单方向','对称分块']):
        for m in ('FeO','Pd'):
            stats.append([label,m,*[round(median(r[k]['stages'][m+'-'+stage] for r in raw),5) for stage in ('fields','project')]])
    times=[[i+1,'全空间' if i%2==0 else '分块',round(r[0]['wall'],6),round(r[1]['wall'],6),round(ratios[i],4)] for i,r in enumerate(raw)]
    return dict(finding=f'包含原子读取、势场构建、投影和写谱后，六组成对加速比的中位数为 {median(ratios):.2f} 倍。两材料未归一谱的最大差值与峰值之比为 {max(errors):.2g}。',
        limits='预编译的进程内计时，两个立方团簇作为一个批次。仅比较同一物理原型和 1536 步的两种实现。未与 FEFF 或 FDMNES 对标，不能外推到实验误差。',
        next='分别增加盒尺寸、网格密度和低对称结构，纳入物理边界与规模回归。',
        machine=dict(arch=platform.machine(),os=platform.system(),python=platform.python_version(),numpy=np.__version__),
        runHash=digest(raw),tables=[
         dict(title='双材料全程 · 逐轮总时间',headers=['轮次','先运行','单轴 / s','分块 / s','加速比'],rows=times),
         dict(title='分段中位数 · 含对称性检查',headers=['实现','体系','网格势场 / s','投影 / s'],rows=stats)])
