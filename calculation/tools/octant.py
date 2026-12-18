"""Restricted parity sectors for a cubic, cell-centred finite-difference cluster."""
import time
import numpy as np
from ofp import require,median,digest,dump
import real_space as rs

def restrict(n,h,v,b):
    require(n%2==0 and h>0,'need an even grid and a positive spacing')
    a=v.reshape((n,)*3)
    dipoles=b.reshape((3,n,n,n))
    for axis in range(3):
        require(np.max(np.abs(a-np.flip(a,axis)))<1e-10,'broken reflection')
        require(np.max(np.abs(a-a.swapaxes(0,axis)))<1e-10,'broken permutation')
        require(np.allclose(dipoles[0].swapaxes(0,axis),dipoles[axis],atol=1.e-15,rtol=1.e-11),'dipole mismatch')
        sign=-1 if axis==0 else 1
        require(np.allclose(dipoles[0],sign*np.flip(dipoles[0],axis),atol=1.e-15,rtol=1.e-11),'wrong parity')
    k=n//2
    # In H=(6I-adjacency)/(2h²)+V the omitted neighbour equals ± the boundary value.
    u=a[k:,k:,k:].copy()
    c=.5/h**2
    u[0,:,:]+=c
    u[:,0,:]-=c
    u[:,:,0]-=c
    return k,u.ravel(),dipoles[0,k:,k:,k:].copy().ravel()*np.sqrt(8)

def small_test(kernel):
    n=6;h=.7
    grid=np.indices((n,)*3,dtype=float).reshape(3,-1)-(n-1)/2
    v=.02*(grid**4).sum(axis=0)+np.cos(grid).sum(axis=0)
    b=grid*np.exp(-.5*(grid**2).sum(axis=0))
    k,u,src=restrict(n,h,v,b)
    z=np.array([.1+.2j,3+.1j,8+.3j])
    whole=rs.response(*rs.project(kernel,n,h,v,b[0],216),z)
    part=rs.response(*rs.project(kernel,k,h,u,src,64),z)
    err=float(max(abs(whole-part)))
    require(err<1.e-10,'small symmetry test')
    return err

def compare(ctx,folder):
    kernel=rs.compile_kernel(folder)
    direct=rs.test(kernel);sym=small_test(kernel)
    z=(np.linspace(0,40,161)+1.5j)/rs.EV
    gridstats=[];timing=[];profiles=[];allruns=[];checks=[];speed=[]
    norm=lambda y:y/(np.trapezoid(y)/(len(y)-1))
    def spectra(n,h,v,src):
        a,bb=rs.project(kernel,n,h,v,src,1536)
        return np.array([-rs.response(a[:m],bb[:m],z).imag/(np.pi*rs.EV) for m in (320,768,1536)])
    for name,grids in ctx['grids'].items():
        pre=None
        for n,(h,vv,b) in grids.items():
            v=vv['中性芯激发']
            secs=[[],[],[]]
            def run(mode):
                start=time.perf_counter()
                if mode==0:y=np.array([spectra(n,h,v,t) for t in b])
                elif mode==1:y=spectra(n,h,v,b[0])
                else:
                    k,u,src=restrict(n,h,v,b)
                    y=spectra(k,h,u,src)
                secs[mode].append(time.perf_counter()-start)
                require(np.isfinite(y).all() and y.min()>=0,'invalid response')
                return y
            outputs={}
            for i in range(3):
                for j in range(3):
                    mode=(i+j)%3
                    result=run(mode)
                    if mode in outputs:require(np.max(abs(result-outputs[mode]))<1e-12,'unstable replay')
                    outputs[mode]=result
            full,one,folded=(outputs[i] for i in range(3))
            truth=full[:,2].mean(axis=0)
            new=folded[2]
            def anis(i):return float(np.ptp(full[:,i],axis=0).max()/full[:,i].mean(axis=0).max())
            def rel(a,b):return float(np.max(abs(a-b))/np.max(abs(b)))
            err=rel(new,truth);half=rel(folded[1],new);orientation=anis(2)
            checks.append(max(err,orientation,half))
            short=norm(full[:,0].mean(axis=0))
            gridstats.append([name,n,*[float('%.4g'%v) for v in (anis(0),orientation,half,err,rel(one[2],truth))]])
            median_times=list(map(median,secs))
            speed.append(median_times[1]/median_times[2])
            timing.append([name,n,*map(lambda x:round(x,5),median_times),round(speed[-1],2),round(median_times[0]/median_times[2],2)])
            if pre is not None:
                profiles.append(dict(label=name,lines={'全空间 320 步':short.round(6).tolist(),'全空间 1536 步':norm(truth).round(6).tolist(),
                                                       '分块 1536 步':norm(new).round(6).tolist()}))
            pre=norm(new)
            allruns.append(dict(system=name,n=n,times=secs,mu=pre.tolist(),raw=new.tolist(),ref=truth.tolist()))
    (folder/'replicas.json').write_text(dump(allruns))
    diffs=[[allruns[i]['system'],round(float(np.mean(abs(np.subtract(allruns[i]['mu'],allruns[i+1]['mu'])))),6)] for i in range(0,len(allruns),2)]
    return dict(finding=f'相比全空间单方向，分块投影的实测加速范围为 {min(speed):.2f}–{max(speed):.2f} 倍。四组中最大相对差异为 {max(checks):.3g}，包含递推加倍与轴间检验。',
        limits='仅限通过反射和轴交换检查的立方模型。计时包含分块检查与三组步数的投影，未包含势场构建。网格误差仍存在，不能推断端到端加速或实验精度改善。',
        next='在不改变投影目标的前提下，检验核区离散与盒边界，加入非立方的回退分支并复测全程。',
        fieldProfiles=profiles,runHash=digest(allruns),
        tables=[dict(title='响应阶段中位耗时 · 三次轮换顺序',headers=['体系','每轴格数','三轴 / s','单轴 / s','分块 / s','对单轴加速','对三轴加速'],rows=timing),
          dict(title='最大差值除以参照峰值',headers=['体系','每轴格数','短步三轴差','长步三轴差','分块加倍差','分块与三轴','单轴与三轴'],rows=gridstats),
          dict(title='分块后两档网格的谱形差异',headers=['体系','网格 MAE'],rows=diffs),
          dict(title='独立小矩阵复核',headers=['直接求逆误差','对称分块误差'],rows=[[float('%.4g'%direct),float('%.4g'%sym)]])])
