"""Run the selected FEFF10 graph in fresh working directories. No experimental data in this module."""
from datetime import datetime, timezone
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import re
import shutil
import secrets
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
MODULES = 'rdinp atomic pot screen opconsat xsph fms mkgtr path genfmt ff2x sfconv'.split()
THREADS = dict(VECLIB_MAXIMUM_THREADS='1', OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1')
LIMIT = 180


def check(valid, reason):
    if not valid:
        raise ValueError(reason)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def write(path, data):
    with path.open('x', encoding='utf-8') as stream:
        stream.write(json.dumps(data, ensure_ascii=False, allow_nan=False, separators=(',', ':')) + '\n')


def deck(system, components):
    check(system in ('FeO','Pd'), '未登记的标准样。')
    lines = (ROOT/'engine/inputs'/system/'base.inp').read_text().splitlines()
    lines = [line for line in lines if not line.startswith(('SCF','COREHOLE'))]
    lines.insert(1, 'COREHOLE ' + dict(none='none', fsr='FSR')[components['hole']])
    if components['potential'] == 'scf':
        lines.insert(2, 'SCF 4.0 0 35 0.2 3')
    return ('\n'.join(lines)+'\n').encode()


def programs(components):
    backend = components['response']
    check(type(backend) is str and re.fullmatch('[a-z][a-z0-9]{1,31}',backend), '未登记的求解器。')
    return {stage: ('blas' if stage=='pot' else backend if stage=='fms' else 'Seq')+'/'+stage
            for stage in MODULES}


def resolve(paths, home):
    runtime = Path(os.environ.get('FEFF_SEQ', Path.home()/'.local/share/xas-feff-runtime/feff10/bin/Seq'))
    result = {}
    for key in sorted(paths):
        file = runtime/key[4:] if key.startswith('Seq/') else Path(home)/'.build'/key
        check(file.is_file() and os.access(file,os.X_OK), '请先编译或配置 FEFF10 模块 '+key)
        result[key] = file.resolve()
    return result


def environment(paths):
    cpu = platform.machine()
    if sys.platform == 'darwin':
        cpu = subprocess.check_output(['sysctl','-n','machdep.cpu.brand_string'], text=True).strip()
    elif Path('/proc/cpuinfo').is_file():
        for line in Path('/proc/cpuinfo').read_text().splitlines():
            if line.startswith('model name'):
                cpu = line.split(':',1)[-1].strip()
                break
    return dict(os=platform.platform(), cpu=cpu, threads=THREADS,
                binaries={key:sha(path) for key,path in paths.items()},
                worker=sha(__file__), python=platform.python_version())


def read_output(folder, system, components):
    log = (folder/'log.txt').read_text(errors='replace')
    check('Launching FEFF version FEFF 10' in log, '需要 FEFF10 运行日志。')
    expected = ('Fe' if system=='FeO' else 'Pd') + ' K edge XANES using '
    expected += 'FSR corehole' if components['hole']=='fsr' else 'no corehole'
    check(expected in log, '谱边或芯空穴与提交不符。')
    calls = re.findall(r'OFP_SCHUR\s+(\d+)\s+(\d+)', log)
    check(bool(calls)==(components['response']=='schur'), '执行的求解器与计划不符。')
    steps = [float(v) for v in re.findall(r'Charge distance=\s*([.\deE+-]+)', log)]
    check(('Convergence reached in' in log)==(components['potential']=='scf')==bool(steps),
          '自洽过程缺失或未收敛。')
    rows = []
    for line in (folder/'xmu.dat').read_text().splitlines():
        if not line.strip() or line.lstrip().startswith('#'):
            continue
        values = [float(v) for v in line.split()]
        check(len(values)==6 and all(map(math.isfinite, values)), 'FEFF 输出损坏。')
        rows.append([values[0],values[3]])
    return dict(raw=rows, input=sha(folder/'feff.inp'), xmu=sha(folder/'xmu.dat'),
                log=sha(folder/'log.txt'), flags=sorted(set(re.findall(r'IEEE_[A-Z_]+', log))),
                schurCalls=len(calls), scf=steps)


def launch(path, cwd, env, log, cancel):
    """wait4 returns rusage for this child only, not a cumulative Python process high-water mark."""
    start = time.perf_counter()
    with subprocess.Popen([path], cwd=cwd, stdin=subprocess.DEVNULL,
                          env=env, stdout=log, stderr=subprocess.STDOUT) as child:
        try:
            while True:
                pid, status, usage = os.wait4(child.pid, os.WNOHANG)
                if pid:
                    child.returncode = os.waitstatus_to_exitcode(status)
                    break
                if cancel is not None and cancel.is_set():
                    raise InterruptedError('研究者取消了作业。')
                if time.perf_counter()-start>LIMIT:
                    raise ValueError('运行超时 '+path.name)
                time.sleep(.001)
        except BaseException:
            child.kill()
            child.wait()
            raise
    end = time.perf_counter()
    check(child.returncode==0, 'FEFF 执行失败，请检查 '+path.name+' 日志。')
    return dict(seconds=end-start, memoryMiB=usage.ru_maxrss/(1048576 if sys.platform=='darwin' else 1024))


def dispatch(node):
    """Derive the executable pipeline from graph edges. Whitelist every binary against the component."""
    items = {v['id']:v for v in node['graph']}
    check(len(items)==len(node['graph']), '计算图有重复节点。')
    order = []
    active = set()
    def visit(k):
        if k in order:
            return
        check(k in items and k not in active, '依赖缺失或成环。')
        active.add(k)
        for source in items[k]['inputs']:
            visit(source)
        active.remove(k)
        order.append(k)
    visit('compare')
    check(set(order)==set(items), '存在未连接到观测量的节点。')
    parts = {key:items[stage]['component'] for key,stage in
             [('response','fms'),('hole','hole'),('potential','potential')]}
    check(parts==node['components'], '组件选择与执行图不符。')
    routes = {k:items[k].get('program',items[k]['component']) for k in order if k in MODULES}
    check(list(routes.items())==list(programs(parts).items()), '模块路径或物理顺序不受支持。')
    return parts,routes


def authorize(node, paths, home):
    """New backends require a separate local approval in the operator's private build folder."""
    extension = node.get('implementation')
    key = node['components']['response']
    if not extension:
        check(key in ('stock','blas','schur'), '未登记的运行组件。')
        return
    exe = paths[key+'/fms']
    pin = Path(home)/'.build'/'approved'/(key+'.json')
    check(pin.is_file(), '新实现尚未获本机批准。')
    approval = json.loads(pin.read_text())
    check(approval==dict(binary=sha(exe), manifest=extension['sha256']),
          '本机批准的程序或实现版本与所选分支不符。')


def execute(frozen, folder, home, progress=None, cancel=None):
    check(hasattr(os,'wait4') and sys.platform in ('darwin','linux'), '需要支持 wait4 的 macOS 或 Linux。')
    nodes = {node['role']:dispatch(node) for node in frozen['branches']}
    paths = resolve({key for _,route in nodes.values() for key in route.values()}, home)
    for node in frozen['branches']:
        authorize(node,paths,home)
    manifest = environment(paths)
    manifest.update(batch=secrets.token_hex(16),started=datetime.now(timezone.utc).isoformat())
    write(folder/'environment.json',manifest)
    trials = []
    for index,job in enumerate(frozen['schedule']):
        parts,route = nodes[job['role']]
        sub = folder/str(job['repeat'])/job['role']/job['system']
        sub.mkdir(parents=True)
        contents = deck(job['system'],parts)
        (sub/'feff.inp').write_bytes(contents)
        stages = {}
        with tempfile.TemporaryDirectory(dir=sub) as scratch, (sub/'log.txt').open('wb') as log:
            shutil.copyfile(sub/'feff.inp', Path(scratch)/'feff.inp')
            env = dict(os.environ, **THREADS, TMPDIR=scratch)
            start = time.perf_counter()
            for i,(stage,key) in enumerate(route.items()):
                if progress:
                    progress(dict(state='running', completed=index*len(MODULES)+i,
                                  total=len(frozen['schedule'])*len(MODULES), **job, stage=stage))
                if cancel is not None and cancel.is_set():
                    raise InterruptedError('研究者取消了作业。')
                stages[stage] = launch(paths[key], scratch, env, log, cancel)
            seconds = time.perf_counter()-start
            shutil.copyfile(Path(scratch)/'xmu.dat',sub/'xmu.dat')
        output = read_output(sub, job['system'], parts)
        trial = dict(**job, wall=seconds, stages=stages, **output)
        write(sub/'trial.json',trial)
        trials.append(trial)
    check(all(manifest[k]==v for k,v in environment(paths).items()), '批次内程序或硬件发生变化。')
    return manifest,trials
