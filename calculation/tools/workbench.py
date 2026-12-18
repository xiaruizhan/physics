"""Local XAS jobs. Inputs are either bundled standards or a user-selected ordered CIF."""
from pathlib import Path
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlsplit
import hashlib, itertools, json, math, os, re, secrets, shutil, subprocess
import sys, tempfile, threading, time, zipfile
from datetime import datetime
from branch_queue import BranchQueue

ROOT = Path(__file__).resolve().parents[1]
MODULES = 'rdinp atomic pot screen opconsat xsph fms mkgtr path genfmt ff2x sfconv'.split()


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write(path, data):
    temp=path.with_suffix('.part')
    temp.write_text(json.dumps(data, ensure_ascii=False, allow_nan=False),encoding='utf-8')
    temp.replace(path)


def make_cluster(cif, index):
    import gemmi
    check(isinstance(cif,str) and 10<len(cif)<=1_500_000, '请选择单相小晶胞 CIF 文件。')
    doc=gemmi.cif.read_string(cif)
    check(len(doc)==1, '请选择单个结构数据块。')
    crystal=gemmi.make_small_structure_from_block(doc.sole_block())
    cell=crystal.cell
    check(min(cell.a,cell.b,cell.c)>1 and cell.volume>5 and cell.volume<1e6, '无效的晶胞。')
    check(0<len(crystal.sites)<=400 and (crystal.spacegroup or crystal.symops), '需要明确空间群或对称操作。')
    check(all(abs(float(s.occ)-1)<1e-6 and 0<s.element.atomic_number<=98 for s in crystal.sites),
          '需要全占位、有明确元素的有序晶体。')
    check(type(index) is int and 0<=index<len(crystal.sites),'吸收位点无效。')
    selected=crystal.sites[index]
    absorber=selected.element.name
    origin=selected.fract
    sites=list(crystal.get_all_unit_cell_sites())
    reciprocal=cell.reciprocal()
    extents=[math.ceil(v*8)+1 for v in [reciprocal.a,reciprocal.b,reciprocal.c]]
    check(len(sites)*math.prod(2*u+1 for u in extents)<=500000,'晶胞或原子团过大。')
    points=[]
    for site in sites:
        d=site.fract-origin
        diff=[v-round(v) for v in [d.x,d.y,d.z]]
        for shift in itertools.product(*(range(-u,u+1) for u in extents)):
            pt=cell.orthogonalize(gemmi.Fractional(*(a+b for a,b in zip(diff,shift))))
            r=pt.length()
            if r<=8+1e-6:
                points.append((r,site.element.name,pt.x,pt.y,pt.z))
    points.sort()
    check(1<len(points)<=850 and points[0][0]<1e-5 and points[1][0]>.4,'无法确定吸收原子或存在重叠位点。')
    check(points[1][0]<4, '4 Å 范围内没有邻居。')
    seen=set()
    for r,el,x,y,z in points:
        pos=tuple(round(v,4) for v in [x,y,z])
        check(pos not in seen,'位点重叠，请先处理结构无序。')
        seen.add(pos)
    elements=sorted({p[1] for p in points[1:]},key=lambda s:(s!=absorber,s))
    check(len(elements)<=7,'局域环境元素超过本工作台支持的七类。')
    lines=['TITLE OFP '+absorber+' K','EDGE K','CONTROL 1 1 1 1 1 1','FMS 4.0 1','RPATH 1.0',
           'XANES 8.0 0.05','AFOLP 1.30','POTENTIALS',f'0 {selected.element.atomic_number} {absorber} -1 -1 0.0001 0']
    for n,el in enumerate(elements,1):
        lines.append(f'{n} {gemmi.Element(el).atomic_number} {el} -1 -1 {sum(p[1]==el for p in points[1:])} 0')
    lines.append('ATOMS')
    for i,(r,el,x,y,z) in enumerate(points):
        lines.append(f'{x:.8f} {y:.8f} {z:.8f} {elements.index(el)+1 if i else 0} {el} {r:.6f} {i}')
    lines.append('END')
    multiplicity=Counter(s.label for s in sites)
    check(len(multiplicity)==len(crystal.sites),'CIF 位点标签应唯一，且空间群展开须保留每个位点。')
    return dict(sites=[{'label':s.label,'element':s.element.name,'count':multiplicity[s.label]} for s in crystal.sites],
                element=absorber,atoms=len(points),first=points[1][0],
                cluster=[[x,y,z,el,r]for r,el,x,y,z in points if r<=4],lines=lines)


def combine_sites(parts, edge):
    """Undo FEFF's per-site scale and combine cross sections before any window normalization."""
    import numpy as np
    low=max(a[0,0] for a,_,_ in parts)
    high=min(a[-1,0] for a,_,_ in parts)
    check(low<=edge+10 and high>=edge+40,'各位点的共同能区未覆盖评分窗口。')
    energy=np.unique(np.concatenate([a[:,0] for a,_,_ in parts]))
    energy=energy[(energy>=low)&(energy<=high)]
    total=sum(n for _,n,_ in parts)
    mu=sum(n*scale*np.interp(energy,a[:,0],a[:,1]) for a,n,scale in parts)/total
    check(np.isfinite(mu).all(),'位点合成结果无效。')
    return np.column_stack((energy,mu))


def deck(lines,v):
    lines=[s for s in lines if not s.startswith('SCF')]
    lines.insert(1,'COREHOLE '+('FSR' if v['components']['hole']=='fsr' else 'none'))
    if v['components']['potential']=='scf':
        lines.insert(2,'SCF 4.0 0 35 0.2 3')
    return '\n'.join(lines)+'\n'


class Jobs:
    def __init__(self, home=ROOT):
        self.home=Path(home)
        sys.path.insert(0,str(self.home/'.build/pydeps'))
        self.data=self.home/'.local/jobs'
        self.data.mkdir(exist_ok=True,parents=True)
        self.executor=ThreadPoolExecutor(max_workers=1)
        self.lock=threading.Lock()
        self.events={}
        self.runtime=Path(os.environ.get('FEFF_SEQ',Path.home()/'.local/share/xas-feff-runtime/feff10/bin/Seq'))
        self.plan=json.loads((ROOT/'dist/calculation/evaluation.json').read_text())
        self.variants={v['id']:v for v in self.plan['models']}
        self.sources={}
        self.branches=BranchQueue(self)

    def executable(self,backend,mod):
        if mod=='fms':
            return self.home/'.build'/backend/mod
        if mod=='pot':
            return self.home/'.build/blas/pot'
        return self.runtime/mod

    def records(self):
        return []

    def status(self):
        import importlib.util
        return dict(ready=importlib.util.find_spec('numpy') is not None and all(os.access(self.executable(b,m),os.X_OK)for b in ('blas','stock','schur') for m in MODULES),
                    cif=importlib.util.find_spec('gemmi') is not None, sources=self.records())

    def get(self,key):
        check(isinstance(key,str)and re.fullmatch('[a-f0-9]{20}',key),'无效的任务编号。')
        folder=self.data/key
        check((folder/'info.json').is_file(),'未找到计算记录。')
        return folder

    def read(self,key):
        folder=self.get(key)
        info=json.loads((folder/'info.json').read_text())
        if info['state'] in ('queued','running') and key not in self.events:
            info.update(state='interrupted',error='计算服务已重启，请重新计算。')
        return info

    def request(self,action,value):
        if action.startswith('branch-'):
            return self.branches.request(action,value)
        if action=='status':
            return self.status()
        if action=='history':
            entries=[]
            for path in sorted(self.data.glob('*/info.json'),key=lambda p:p.stat().st_mtime,reverse=True)[:100]:
                entries.append({k:v for k,v in self.read(path.parent.name).items() if k not in ('curve','stages')})
            return entries
        if action=='load':
            check(value['id'] in self.sources,'未知样品。')
            cif,xdi=self.sources[value['id']]
            return dict(cif=cif.read_text(encoding='utf-8-sig'),xdi=xdi.read_text(encoding='utf-8-sig'))
        if action=='check':
            result=make_cluster(value['cif'],value['site'])
            del result['lines']
            return result
        if action=='job':
            return self.read(value['id'])
        if action=='recover':
            folder=self.get(value['id'])
            path=folder/'structure.cif'
            return dict(cif=path.read_text() if path.exists() else '')
        if action=='cancel':
            key=value['id']
            self.get(key)
            if key in self.events:
                self.events[key].set()
            return self.read(key)
        check(action=='start','操作不受支持。')
        v=self.variants[value['model']]
        material=value['material']
        check(material in ('FeO','Pd','custom'),'材料无效。')
        check(isinstance(value.get('name'),str) and 0<len(value['name'])<=120,'请为实验命名。')
        edge=float(value['edge'])
        check(math.isfinite(edge)and 50<edge<200000,'请输入以 eV 为单位的 K 边能量。')
        if material=='custom':
            cluster=make_cluster(value['cif'],value['site'])
            lines=cluster['lines']
            check(cluster['element']==value['absorber'],'吸收元素不符，请检查位点。')
        else:
            check(edge==self.plan['reference']['systems'][material]['edge'],'标准样边位不可修改。')
            lines=(ROOT/'engine/inputs'/material/'base.inp').read_text().splitlines()
        batch=[]
        if material=='custom' and value.get('weighted') is True:
            batch=[dict(index=i,**t) for i,t in enumerate(cluster['sites']) if t['element']==cluster['element']]
            check(1<len(batch)<=8,'多位点计算支持同一元素的 2 到 8 个位点。')
        with self.lock:
            check(len(self.events)<4,'队列已满，请先等待现有任务完成。')
            key=secrets.token_hex(10)
            folder=self.data/key
            folder.mkdir()
            if material=='custom':
                (folder/'structure.cif').write_text(value['cif'])
            (folder/'feff.inp').write_text(deck(lines,v))
            info=dict(id=key,model=v['id'],material=material,edge=edge,name=value['name'],stage='',
                      state='queued',created=datetime.now().astimezone().isoformat(timespec='seconds'),
                      batch=batch,stages={},input=sha(folder/'feff.inp'),site=value.get('site',0),absorber=value.get('absorber',''))
            write(folder/'info.json',info)
            self.events[key]=threading.Event()
            self.executor.submit(self.run,folder,v,info)
        return dict(id=key)

    def run(self,folder,v,info):
        backend=v['components']['response']
        event=self.events[info['id']]
        try:
            import numpy as np
            paths={m:self.executable(backend,m) for m in MODULES}
            check(all(os.access(p,os.X_OK) for p in paths.values()),'FEFF 模块不齐，请先完成本机编译。')
            write(folder/'runtime.json',dict(sha256={k:sha(p)for k,p in paths.items()},parent=v['sha256'],threads=1))
            info.update(flagged=False)
            if info['batch']:
                parts=[]
                cif=(folder/'structure.cif').read_text()
                info.pop('input')
                (folder/'feff.inp').unlink()
                for number,part in enumerate(info['batch']):
                    sub=folder/('site-'+str(part['index']))
                    sub.mkdir()
                    lines=make_cluster(cif,part['index'])['lines']
                    (sub/'feff.inp').write_text(deck(lines,v))
                    part.update(input=sha(sub/'feff.inp'))
                    info.update(current=part['label'])
                    curve=self.single(folder,sub,info,paths,backend,event,v,number,part)
                    header=(sub/'xmu.dat').read_text(errors='replace')
                    scale=re.search(r'used to normalize mu\s+([0-9.eE+-]+)',header)
                    check(scale and 0<float(scale[1])<math.inf,'无法识别 FEFF 截面归一化系数。')
                    part.update(scale=float(scale[1]))
                    parts.append((curve,part['count'],part['scale']))
                curve=combine_sites(parts,info['edge'])
                np.savetxt(folder/'weighted.csv',curve,delimiter=',',header='energy_eV,mu')
                info.update(weighted_sha=sha(folder/'weighted.csv'))
            else:
                curve=self.single(folder,folder,info,paths,backend,event,v,0,info)
            info.update(state='done',curve=curve.tolist(),seconds=sum(info['stages'].values()),
                        completed=len(MODULES)*max(1,len(info['batch'])))
        except InterruptedError:
            info.update(state='cancelled')
        except Exception as exc:
            info.update(state='failed',error=str(exc)[:400])
        finally:
            write(folder/'info.json',info)
            with self.lock:
                self.events.pop(info['id'],None)

    def single(self,root,folder,info,paths,backend,event,v,number,part):
        import numpy as np
        with tempfile.TemporaryDirectory(dir=self.data) as scratch,(folder/'log.txt').open('wb') as log:
            shutil.copyfile(folder/'feff.inp',Path(scratch)/'feff.inp')
            env=dict(os.environ,TMPDIR=scratch,VECLIB_MAXIMUM_THREADS='1',OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1')
            for mod,path in paths.items():
                if event.is_set():
                    raise InterruptedError()
                info.update(stage=mod,state='running',completed=number*len(MODULES)+MODULES.index(mod))
                write(root/'info.json',info)
                start=time.monotonic()
                with subprocess.Popen([path],cwd=scratch,stdin=subprocess.DEVNULL,env=env,stdout=log,stderr=subprocess.STDOUT) as proc:
                    while True:
                        try:
                            proc.wait(timeout=.1)
                            break
                        except subprocess.TimeoutExpired:
                            if event.is_set() or time.monotonic()-start>180:
                                proc.kill()
                                proc.wait()
                                if event.is_set():
                                    raise InterruptedError()
                                raise ValueError('单个模块运行超时。')
                    check(not proc.returncode,'FEFF 模块运行失败，请查看日志。')
                info['stages'][mod]=info['stages'].get(mod,0)+(time.monotonic()-start)
            shutil.copyfile(Path(scratch)/'xmu.dat',folder/'xmu.dat')
        txt=(folder/'log.txt').read_text(errors='replace')
        if v['components']['potential']=='scf':
            check('Convergence reached in' in txt,'自洽未收敛。')
        check(('OFP_SCHUR' in txt)==(backend=='schur'),'FMS 后端不符。')
        curve=np.loadtxt(folder/'xmu.dat',usecols=(0,3))
        check(len(curve)>20 and np.isfinite(curve).all()and np.all(np.diff(curve[:,0])>0),'计算谱不完整。')
        part.update(log=sha(folder/'log.txt'),xmu=sha(folder/'xmu.dat'),flagged='IEEE_' in txt)
        info['flagged']=info['flagged'] or part['flagged']
        return curve

    def api(self,h):
        path=urlsplit(h.path).path
        try:
            host=h.headers.get('Host','')
            check(host in ('127.0.0.1:'+str(h.server.server_port),'localhost:'+str(h.server.server_port))
                  and h.headers.get('Origin','http://'+host)=='http://'+host,'仅允许本地工作台。')
            branch_file=re.fullmatch(r'/api/xas/branch-(archive|outbox)/([0-9a-f]{20})',path)
            if h.command=='GET' and branch_file:
                filename,kind,payload=self.branches.download(branch_file[2],branch_file[1])
                h.send_response(200)
                h.send_header('Content-Type',kind)
                h.send_header('Content-Disposition','attachment; filename="'+filename+'"')
                h.send_header('Content-Length',str(len(payload)))
                h.send_header('Cache-Control','no-store')
                h.end_headers()
                h.wfile.write(payload)
                return
            if h.command=='GET' and path.startswith('/api/xas/archive/'):
                key=path.split('/')[-1]
                check(key not in self.events,'请等待任务结束。')
                folder=self.get(key)
                import io
                stream=io.BytesIO()
                with zipfile.ZipFile(stream,'w',zipfile.ZIP_DEFLATED) as archive:
                    for sub in [folder,*folder.glob('site-*')]:
                        for name in ('info.json','log.txt','xmu.dat','runtime.json','feff.inp','structure.cif','weighted.csv'):
                            if (sub/name).is_file():
                                archive.write(sub/name,(sub/name).relative_to(folder))
                h.send_response(200)
                h.send_header('Content-Type','application/zip')
                h.send_header('Content-Disposition','attachment; filename="XAS-'+key+'.zip"')
                h.send_header('Content-Length',str(stream.tell()))
                h.end_headers()
                h.wfile.write(stream.getvalue())
                return
            size=int(h.headers.get('Content-Length','0'))
            check(h.command=='POST' and h.headers.get_content_type()=='application/json' and 0<size<=2200000,'仅接受 JSON 请求。')
            result=self.request(path.split('/')[-1],json.loads(h.rfile.read(size)))
            code=200
        except Exception as exc:
            result={'error':str(exc)[:320]}
            code=400
        payload=json.dumps(result,ensure_ascii=False,allow_nan=False).encode()
        h.send_response(code)
        h.send_header('Content-Type','application/json;charset=utf-8')
        h.send_header('Cache-Control','no-store')
        h.send_header('Content-Length',str(len(payload)))
        h.end_headers()
        h.wfile.write(payload)


if __name__=='__main__':
    from argparse import ArgumentParser
    parser=ArgumentParser()
    parser.add_argument('--port',type=int,default=8789)
    args=parser.parse_args()
    jobs=Jobs()
    class Local(SimpleHTTPRequestHandler):
        def __init__(self,*args,**kwargs):
            super().__init__(*args,directory=str(ROOT/'dist/calculation'),**kwargs)
        def do_POST(self):
            jobs.api(self)
        def do_GET(self):
            if self.path.startswith('/api/xas/'):
                return jobs.api(self)
            if urlsplit(self.path).path in ('/','/index.html'):
                data=(ROOT/'dist/calculation/index.html').read_text().replace('<body>','<body data-runner>').encode()
                self.send_response(200)
                self.send_header('Content-Type','text/html;charset=utf-8')
                self.send_header('Content-Length',str(len(data)))
                self.end_headers()
                self.wfile.write(data)
                return
            super().do_GET()
    with ThreadingHTTPServer(('127.0.0.1',args.port),Local) as server:
        print(f'http://127.0.0.1:{server.server_port}/',flush=True)
        server.serve_forever()
