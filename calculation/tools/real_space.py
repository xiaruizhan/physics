"""Exploratory finite-cluster response. No fitted energy shift and no experimental spectrum input."""
from ctypes import CDLL,c_double,c_int
import subprocess,os,sys,time
import numpy as np
from ofp import ROOT,require,digest
from atlas_data import db,orjson,filehash
EV=27.211386245988
BOHR=.529177210903

def compile_kernel(work):
    dest=work/'projection.so'
    subprocess.run([os.environ.get('CXX','c++'),'-std=c++17','-O3','-fPIC',
                    '-dynamiclib' if sys.platform=='darwin' else '-shared',
                    ROOT/'engine/projected.cpp','-o',dest],check=True,timeout=90,
                    env=dict(os.environ,CLANG_MODULE_CACHE_PATH=str(work/'clang')))
    f=CDLL(str(dest)).ofp_krylov
    ptr=np.ctypeslib.ndpointer(dtype=np.float64,ndim=1,flags='C_CONTIGUOUS')
    f.argtypes=[c_int,c_double,ptr,ptr,c_int,ptr,ptr]
    f.restype=c_int
    return f

def field(atom,hole=False):
    # Radial electron count q(r)=4 pi r^2 rho. Boundary: isolated neutral atom.
    r=np.asarray(atom['r'],dtype=float)
    q=np.asarray(atom['density'],dtype=float)
    z=atom['z']
    require(np.all(np.diff(r)>0) and r[0]>0 and np.all(q>=0),'radial grid')
    q*=z/np.trapezoid(q,r)
    core=np.asarray(atom['orbitals'][0]['density'])
    if hole:
        # Transfer one 1s electron to the outermost occupied shell. No tuning to spectra.
        top=max(o['n'] for o in atom['orbitals'])
        outer=np.sum([o['density'] for o in atom['orbitals'] if o['n']==top],axis=0)
        q=q-core/np.trapezoid(core,r)+outer/np.trapezoid(outer,r)
        require(q.min()>-1e-6,'negative density')
    def integral(y):return .5*np.diff(r)*(y[1:]+y[:-1])
    inside=np.r_[0.,np.cumsum(integral(q))]
    outside=np.r_[np.cumsum(integral(q/r)[::-1])[::-1],0.]
    exchange=np.cbrt(3*np.maximum(q,0)/(4*np.pi**2*r*r))
    v=(inside-z)/r+outside-exchange
    require(abs(inside[-1]-z)<1e-7 and np.isfinite(v).all(),'Poisson consistency')
    return r,v,core

def atoms(root):
    with db(root,'physics') as c:
        atoms={symbol:orjson.loads(data) for symbol,data in c.execute('select symbol,data from atoms')}
    fields={name:field(a) for name,a in atoms.items()}
    return atoms,fields

def cluster(m):
    rows=[]
    lines=(ROOT/'engine/inputs'/m/'base.inp').read_text().split('\nATOMS\n')[1].splitlines()
    for raw in lines:
        line=raw.strip()
        if not line or line.startswith('*') or line.startswith('END'):continue
        x,y,z,_,name,*_=line.split()
        position=np.array([x,y,z],dtype=float)
        if np.linalg.norm(position)<=4.: rows.append((name,position/BOHR))
    require(np.linalg.norm(rows[0][1])==0 and len(rows)>1,'absorber order')
    return rows

def potentials(atoms,fields,m,n,length=12.8):
    h=length/n
    grid=h*(np.indices((n,n,n),dtype=float).reshape(3,-1).T-(n-1)/2)
    radii=np.linalg.norm(grid,axis=1)
    c=cluster(m)
    name=c[0][0]
    r,v,core=fields[name]
    atom=np.interp(radii,r,v)
    neighborhood=np.zeros_like(atom)
    for el,d in c[1:]:
        # Cell-centre values with a finite spherical cell average at a nucleus.
        dist=np.linalg.norm(grid-d,axis=1)
        rr,pot,_=fields[el]
        radius=h*(3/(4*np.pi))**(1/3)
        near=dist<radius
        dist[near]=2*radius/(3-(dist[near]/radius)**2)
        neighborhood+=np.interp(dist,rr,pot)
    _,screened,_=field(atoms[name],True)
    phi=np.sqrt(np.maximum(np.interp(radii,r,core),0))/radii
    sources=np.ascontiguousarray((grid*phi[:,None]).T)
    return h,{'孤立原子':atom,'晶体团簇':atom+neighborhood,
              '中性芯激发':np.interp(radii,r,screened)+neighborhood},sources

def project(kernel,n,h,v,b,k):
    alpha,beta=np.empty(k),np.empty(k)
    require(v.size==b.size==n**3,'grid mismatch')
    m=kernel(n,h,np.ascontiguousarray(v,dtype=float).ravel(),np.ascontiguousarray(b,dtype=float).ravel(),k,alpha,beta)
    require(m>0,'invalid recurrence')
    return alpha[:m],beta[:m]

def response(a,b,z):
    g=0j
    for j in range(len(a)-1,-1,-1):
        g=1/(z-a[j]-(b[j]**2*g if j<len(a)-1 else 0j))
    return g

def test(kernel):
    rng=np.random.default_rng(73)
    n=4;h=.72;size=n**3
    v=rng.normal(size=size)
    b=rng.normal(size=size)
    b/=np.linalg.norm(b)
    I=np.eye(n)
    T=(2*I-np.eye(n,k=1)-np.eye(n,k=-1))/(2*h*h)
    kron=lambda x,y,z:np.kron(np.kron(x,y),z)
    H=kron(T,I,I)+kron(I,T,I)+kron(I,I,T)+np.diag(v)
    a,bb=project(kernel,n,h,v,b,100)
    z=np.array([.2+.15j,3+.1j,6+.25j])
    exact=np.array([b@np.linalg.solve(t*np.eye(size)-H,b) for t in z])
    err=float(np.max(np.abs(response(a,bb,z)-exact)))
    require(err<1e-10,'direct inverse disagreement')
    return err

def solve(ctx,folder):
    kernel=compile_kernel(folder)
    error=test(kernel)
    rows=[];diff=[];profiles=[]
    for m,grids in ctx['grids'].items():
        previous={}
        for n,(h,cases,b) in grids.items():
            curves={}
            for name,v in cases.items():
                start=time.perf_counter()
                z=(np.linspace(0,40,161)+1.5j)/EV
                low=[];high=[]
                for src in b:
                    a,bb=project(kernel,n,h,v,src,320)
                    low.append(-response(a[:160],bb[:160],z).imag/(np.pi*EV))
                    high.append(-response(a,bb,z).imag/(np.pi*EV))
                elapsed=time.perf_counter()-start
                require(np.min(high)>=0 and np.isfinite(high).all(),'spectral measure')
                y=np.mean(high,axis=0)
                l=np.mean(low,axis=0)
                norm=lambda f:f/(np.trapezoid(f)/(len(f)-1))
                curves[name]=norm(y)
                rows.append([m,n,name,round(elapsed,4),round(float(np.mean(np.abs(norm(y)-norm(l)))),6),
                             round(float(np.max(np.ptp(high,axis=0))/y.max()),6)])
                if name in previous:
                    diff.append([m,name,round(float(np.mean(np.abs(previous[name]-curves[name]))),5),
                                 round(float(np.mean(np.abs(curves['晶体团簇']-curves[name]))),5) if '晶体团簇' in curves else None])
            previous=curves
            if n==40:
                diff[-3][-1]=round(float(np.mean(np.abs(curves['孤立原子']-curves['晶体团簇']))),5)
                profiles.append(dict(label=m,lines={k:v.round(6).tolist() for k,v in curves.items()}))
    maxdiff=max(t[2] for t in diff)
    return dict(finding=f'三维团簇求解器通过小矩阵直接求逆检验。两档网格间最大谱形 MAE 为 {maxdiff:.4f}，尚不能把差异归因于芯空穴。',
        limits='探索性偶极投影，零点取模型真空势。未投影占据态、未做固体自洽，核区网格、边界与能量参考尚未收敛。不能作为实验谱或 FDMNES 成绩。',
        next='验证核区离散误差与边界，正交投影占据态后再引入固体自洽和绝对能量参考。',
        fieldProfiles=profiles,tables=[dict(title='在相同能窗下面积归一后的谱差',headers=['体系','势场','换网格 MAE','相对团簇 MAE'],rows=diff),
          dict(title='投影耗时与数值验收',headers=['体系','每轴网格数','势场','投影 / s','160 与 320 步 MAE','三轴相对极差'],rows=rows),
          dict(title='复数预解式与直接求逆对照',headers=['维数','复能量数','最大绝对误差'],rows=[[64,3,float(f'{error:.4g}')]])])
