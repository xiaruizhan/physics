"""Validate contributions, recompute results and build the static XAS site (stdlib only)."""
import hashlib
import json
import math
import re
import shutil
from science import integrate
from pathlib import Path
from statistics import mean, median

BASE = Path(__file__).resolve().parents[1]
MODULES = 'rdinp atomic pot screen opconsat xsph fms mkgtr path genfmt ff2x sfconv'.split()
COHORT = ('xas-k', 'XAS-K/0.2.0', 'apple-m4-serial', 'feff-20261218-210939')


def require(condition, why):
    if not condition:
        raise ValueError(why)


def load(path):
    def unique(pairs):
        d = dict(pairs)
        require(len(d) == len(pairs), f'{path}: duplicate field')
        return d
    return json.loads(path.read_text(encoding='utf-8'), object_pairs_hook=unique)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def word(text):
    return isinstance(text, str) and bool(re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9._-]{0,63}', text))


def registry(name, root=BASE):
    records = {}
    for src in sorted((root/name).glob('*.json')):
        obj = load(src)
        require(word(src.stem) and src.stem == obj['id'], str(src))
        records[src.stem] = obj
    return records


def fields(obj, required):
    for key in required.split():
        value = obj.get(key)
        require(isinstance(value, str) and value.strip() and len(value) <= 500 and
                not any(x in value for x in '<>'), 'invalid text field '+key)


def check_arch(a, components, tasks):
    fields(a, 'title method hypothesis experiment')
    require(a['tasks'] and set(a['tasks']) <= tasks.keys(), 'unknown task')
    known = {'structure'}
    nodes = set()
    for node in a['stages']:
        fields(node, 'title')
        sid = node['id']
        require(word(sid) and sid not in nodes, 'duplicate node')
        require(node['inputs'] and set(node['inputs']) <= known, 'missing or cyclic dependency')
        require(word(node['output']) and node['output'] not in known, 'duplicate output')
        require(node['options'] and len(set(node['options'])) == len(node['options']), 'empty/duplicate options')
        for k in node['options']:
            require(k in components and components[k]['stage'] == sid, 'incompatible component '+k)
        known.add(node['output'])
        nodes.add(sid)
    required = {'mu'}
    for node in reversed(a['stages']):
        require(node['output'] in required, 'unused stage')
        required.remove(node['output'])
        required.update(node['inputs'])
    require(required == {'structure'}, 'XAS forward graph must map structure to mu')
    for loop in a['feedback']:
        require(loop['stage'] in nodes, 'unknown feedback stage')
        fields(loop, 'state stop')


def finite(x):
    return type(x) in (float, int) and math.isfinite(x)


def curve(y):
    require(len(y) == 121 and all(finite(v) for v in y), 'invalid spectrum')
    require(abs(sum(y) - (y[0] + y[-1])/2 - 120) < 1e-6, 'expected unit window mean')
    return y


def measure(item, arch, ref, official=False):
    require(item['task'] in arch['tasks'] and item['task'] == ref['id']
            and item['protocol'] == ref['version'], 'wrong task/protocol')
    fields(item, 'machine cohort source variant')
    if official:
        require(tuple(item[k] for k in ['task','protocol','machine','cohort']) == COHORT, 'mixed cohorts')
    require(set(item['components']) == {s['id'] for s in arch['stages']}, 'wrong stages')
    for s in arch['stages']:
        require(item['components'][s['id']] in s['options'], 'component not registered in architecture')
    require(item['systems'].keys() == ref['systems'].keys(), 'incomplete cohort')
    times = [0.0]*3
    metrics = {}
    for key, record in item['systems'].items():
        y = curve(record['mu'])
        errors = [mean(abs(a-b) for a, b in zip(y, c['mu'])) for c in ref['systems'][key]['scans']]
        trials = record['trials']
        require(len(trials) == 3, 'need 3 independent trials')
        for i, run in enumerate(trials):
            wall = run['wall']
            stages = run['stages']
            require(finite(wall) and wall > 0 and stages and all(word(k) for k in stages), 'invalid wall time or stage')
            require(all(finite(x) and x > 0 for x in stages.values()), 'invalid timing')
            require(0 <= wall - sum(stages.values()) < .1, 'clock mismatch')
            require(re.fullmatch('[a-f0-9]{64}',run['xmu']), 'missing raw output digest')
            require(all(finite(x) and x >= 0 for x in run.get('scf',[])), 'invalid SCF')
            if official:
                require(set(stages) == set(MODULES), 'incomplete timing')
                require(bool(run.get('scf')) == (item['architecture']=='A02'), 'SCF mismatch')
            times[i] += wall
        metrics[key] = {'error': mean(errors),'seconds': median(t['wall'] for t in trials),
                        'times':[t['wall'] for t in trials]}
    metrics['all'] = {'error':mean(d['error'] for d in metrics.values()),'seconds':median(times),'times':times}
    return metrics


def frontier(metrics):
    points = [(r['seconds'],round(r['error'],6)) for r in metrics]
    for r, (t,e) in zip(metrics,points):
        r['front'] = not any(x <= t and y <= e and (x < t or y < e) for x,y in points)


def compile_data(root=BASE):
    tasks, comps, arches, entries = [registry(name,root) for name in ('tasks','components','architectures','submissions')]
    known = load(root/'reference/reviewed.json')
    for path, sig in known['files'].items():
        require(digest(root/path)==sig, 'reviewed file changed: '+path)
    ref = load(root/'reference/xas-k.json')
    require(ref['grid']==[10,40,.25] and ref['version']==COHORT[1], 'unexpected grid or version')
    for system in ref['systems'].values():
        for scan in system['scans']:
            curve(scan['mu'])
    probes = load(root/'reference/sensitivity.json')
    for y in probes.values():
        curve(y)
    for t in tasks.values():
        fields(t,'title observable summary metric requirement source')
        require(t['status'] in ('development','design') and t['source'].startswith('https://'), 'task release')
        require(t['systems'] and t['methods'] and all(isinstance(x,str) and x.strip() for x in t['systems']+t['methods']), 'empty task')
    for c in comps.values():
        fields(c,'stage name language description check entry')
        require(word(c['stage']), 'invalid component stage')
    for a in arches.values():
        check_arch(a,comps,tasks)
    models = []
    for key, submission in entries.items():
        if key not in known['ids']:
            tags = submission.get('tags', {})
            require(tags.get('algorithm')==submission['variant'] and
                    tags.get('systems')==sorted(submission['systems']) and
                    tags.get('observable')==tasks[submission['task']]['observable'], 'invalid contribution tags')
        require(submission['architecture'] in arches, 'unknown architecture')
        official = key in known['ids']
        stats = measure(submission,arches[submission['architecture']],ref,official)
        if official:
            require('submissions/'+key+'.json' in known['files'],'unverified record')
            models.append(dict(**submission,stats=stats))
    require(len(models)==len(known['ids']) and models, 'missing results')
    for v in models:
        ctrl = next(b for b in models if b['architecture']==v['architecture'] and
            b['components']['hole']==v['components']['hole'] and b['components']['response']=='blas')
        delta = max(abs(u-w) for k,c in v['systems'].items() for u,w in zip(c['mu'],ctrl['systems'][k]['mu']))
        require(delta <= 2e-5, 'non-equivalent kernel')
    for s in ('all', *ref['systems']):
        frontier([v['stats'][s] for v in models])
    catalog = {key:load(root/'catalog'/(key+'.json')) for key in ('methods','systems','ti','observables')}
    catalog['notes'] = list(registry('notes', root).values())
    for note in catalog['notes']:
        fields(note,'title kind summary algorithm observable system')
        require(note['reference']!=note['method'], 'same note comparison')
        require(isinstance(note['body'],str) and 0<len(note['body'])<=30000,'invalid note body')
        require(note['method'] in known['ids'] and note['reference'] in known['ids']
                and note['task']==ref['id'] and note['system'] in ref['systems'] and
                note['observable']==tasks[note['task']]['observable'], 'note references')
    methods = catalog['methods']
    require(len({m['id'] for m in methods})==len(methods), 'duplicate method')
    for entry in methods:
        fields(entry,'name category method inputs summary limits')
        require(word(entry['id']) and entry['url'].startswith('https://') and
                entry['classes'] and set(entry['classes']) <= {'solid','molecule','shell','mixture','foil'}
                and entry['targets'] and set(entry['targets'])<=catalog['observables'].keys()
                and len(entry['chain'])==4,'method metadata')
    for key, labels in catalog['observables'].items():
        require(word(key) and len(labels)==5 and all(isinstance(t,str) and t.strip() and
                not any(c in t for c in '<>') for t in labels),'observable metadata')
    require(all(len(s)==2 and all(re.fullmatch(r'[A-Za-z0-9().+-]+',k) for k in s)
                for s in catalog['systems']), 'invalid nominal system')
    ti=catalog['ti']
    require(ti['url'].startswith('https://') and all(len(pair)==2 and set(pair)<={m['id'] for m in methods}
                for pair in ti['pairs']), 'invalid literature reference')
    require(all(len(s)==8 and all(finite(x) and x<=math.log10(2) for x in s[2:]) for s in catalog['ti']['samples']),'invalid Ti pair')
    return integrate(root, dict(catalog=catalog,tasks=tasks,components=comps,architectures=arches,
                                models=models,reference=ref,probes=probes), known, load)


def add_baselines(data):
    catalog=data['catalog']
    baselines=load(BASE/'catalog/baselines.json')
    methods={m['id']:m for m in catalog['methods']}
    require(methods.keys()==baselines.keys(),'every method needs exactly one baseline')
    by_variant={entry['variant']:entry for entry in data['models']}
    ti=catalog['ti']
    for method,b in baselines.items():
        fields(b,'protocol system conditions target')
        require(b['version']==1 and b['observable'] in methods[method]['targets'],'baseline target')
        require(set(b)=={'version','kind','protocol','system','observable','conditions','target'}|({'references'} if method=='feff' else set()),'baseline fields')
        if b['kind']=='measured':
            require(method=='feff' and b['target'] in b['references'] and b['target']=='stock-none','wrong scored anchor')
            for variant,pin in b['references'].items():
                require(variant in by_variant and by_variant[variant]['sha256']==pin,'changed baseline')
            b['model']=by_variant[b['target']]['id']
        elif b['kind']=='paper':
            require(b['target']=='interacting' and b['observable']=='mu','invalid literature reference')
            b['pairs']=[i for i,pair in enumerate(ti['pairs']) if method in pair]
            require(len(b['pairs'])==2,'missing pairwise data')
        else:
            require(b['kind']=='pending','unknown baseline status')
    catalog['baselines']=baselines
    return baselines


def build():
    data = compile_data()
    add_baselines(data)
    dest = BASE/'dist/calculation'
    dest.mkdir(parents=True,exist_ok=True)
    for file in (BASE/'site').iterdir():
        if file.is_file() and file.suffix in {'.html','.css','.js','.svg'}:
            shutil.copyfile(file, dest/file.name)
    from ofp import registry as studies, execute, package, digest as object_digest
    public = studies()
    for record in public['records'].values():
        plan=public['plans'][record['plan']]
        require(record['files'].get('frozen')==object_digest(package(data)),'reference snapshot drift')
        if plan['access']=='public':
            checked=execute(plan,data,public['people'])
            require(checked['output']==record['output'] and checked['files']['frozen']==record['files']['frozen'],'replay mismatch')
    data['research']=public
    import branches
    data['branches']=branches.registry()
    import atlas_index
    data['index']=atlas_index.install(dest)
    from software import load_software
    data['software']=load_software(BASE,data)
    from contributions import registry as contributions
    from publication import publication, workflows
    data['contributions']=contributions()
    data['publication']=publication(BASE,data)
    data['workflows']=workflows(BASE,data)
    from adjudication import public_checks
    data['checks']=public_checks(data['contributions'])
    for name in ['contributions','publication','workflows','checks']:
        (dest/(name+'.json')).write_text(json.dumps(data[name],ensure_ascii=False,allow_nan=False)+'\n', encoding='utf-8')
    (dest/'research.json').write_text(json.dumps(public,ensure_ascii=False,allow_nan=False)+'\n')
    raw = json.dumps(data,ensure_ascii=False,allow_nan=False,separators=(',',':'))
    (dest/'evaluation.json').write_text(raw+'\n', encoding='utf-8')
    (dest/'registry.js').write_text('const DB = '+raw+';\n',encoding='utf-8')
    (dest.parent/'index.html').write_text('<!doctype html><html lang="en"><meta charset="utf-8"><title>Open First Principles</title><meta http-equiv="refresh" content="0; url=./calculation/"><a href="./calculation/">Open First Principles</a></html>')
    print('Scored',len(data['models']),'development entries. Architecture proposals',len(data['architectures']))
    print('Frontier', [m['id'] for m in data['models'] if m['stats']['all']['front']])
    return dest


if __name__ == '__main__':
    build()
