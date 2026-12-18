"""Experimental diagnostics, controlled branch comparisons and admission checks."""
from itertools import combinations
from math import isfinite
from statistics import mean, median
import re


def check(test, message):
    if not test:
        raise ValueError(message)


def mae(a, b):
    check(len(a) == len(b) == 121, 'expected full energy window')
    return mean(abs(x-y) for x,y in zip(a,b))


def features(y):
    """Trapezoidal weights on 0.25 eV grid. No reference alignment or peak fitting."""
    check(len(y) == 121 and all(isfinite(t) for t in y), 'feature support')
    def integral(a):
        return (sum(a[1:-1])+(a[0]+a[-1])/2)*0.25
    area = integral(y)
    check(area > 0, 'invalid area')
    result = {'centroid_eV':integral([(10+j/4)*t for j,t in enumerate(y)])/area}
    for i in range(3):
        result[f'area_{10+i*10}_{20+i*10}'] = integral(y[40*i:40*i+41])/area
    return result


def experimental(y, scans):
    model = features(y)
    measured = []
    for scan in scans:
        obs = features(scan['mu'])
        measured.append(dict(id=scan['id'], station=scan['station'], date=scan['date'],
                             mae=mae(y,scan['mu']), **{k:abs(v-obs[k]) for k,v in model.items()}))
    pairs = [dict(a=a['id'],b=b['id'],sameFacility=a['station']==b['station'],
                  mae=mae(a['mu'],b['mu'])) for a,b in combinations(scans,2)]
    dispersion = [p['mae'] for p in pairs]
    errors = {k:mean(row[k] for row in measured) for k in ['mae', *model]}
    by_site = {name:mean(row['mae'] for row in measured if row['station']==name)
               for name in sorted({s['station'] for s in scans})}
    return dict(scans=measured,errors=errors,model=model,stations=by_site,
                comparisons=pairs,pairs=len(dispersion),spread=median(dispersion) if dispersion else None)


def gate(policy, systems, reviewed=None):
    """A frozen development policy always fails closed, even on a perfect fit.

    For a future release, upper bounds must come from an independent paired
    evaluation grouped by specimen and site, never from the submission file.
    """
    checks = {'structureConfirmed','sameBatchReplicates','referenceFoilAndResolution',
              'preEdgeAndEdgeCovered','heldOutSpecimensAndFacilities',
              'independentReproduction','intermediateNumericsCleared'}
    truth = policy.get('independentTruth', {})
    reasons = [k for k in sorted(checks.union(truth)) if truth.get(k) is not True]
    metrics = policy.get('required', [])
    if not systems or not {'mae','centroid_eV','area_10_20','area_20_30','area_30_40',
                            'edge_eV','preEdgeArea'}.issubset(metrics) or policy.get('quantile') != .95:
        reasons.append('incompleteProtocol')
    if policy['release'] != 'independent':
        reasons.append('development')
    limits = policy.get('limits')
    if not limits:
        reasons.append('noPredeclaredLimits')
    if not reviewed:
        reasons.append('missingIndependentBounds')
    else:
        for system in systems:
            for metric in metrics:
                limit = (limits or {}).get(system,{}).get(metric)
                value = reviewed.get(system,{}).get(metric)
                if not (all(type(t) in (float,int) and isfinite(t) and t>=0 for t in (limit,value))
                        and value<=limit):
                    reasons.append(system+'/'+metric)
    return dict(accepted=not reasons, reasons=reasons)


def admission(scientific, evidence):
    """Policy for independent architecture admission and a stricter deployment tier."""
    obligations = ['closedLoop','independentReviewer','reproducible','testsComplete','ablation']
    missing = [k for k in obligations if evidence.get(k) is not True]
    if not scientific['accepted']:
        missing.append('experiment')
    # These are judgments from the independent record, not a novelty claim on a form.
    if not any(evidence.get(k) is True for k in ('newArchitecture','newPhysics','meaningfulAccuracyGain')):
        missing.append('noSubstantiveContribution')
    deploy = ['allScalesNonSlower','noCriticalRegression','memoryWithinBudget',
              'failureRateWithinBudget','strictGain']
    return dict(admitted=not missing,
                production=not missing and all(evidence.get(k) is True for k in deploy),missing=missing)


def changes(a,b):
    before, after = a['components'], b['components']
    return {k:after.get(k) for k in before.keys() | after.keys() if before.get(k) != after.get(k)}


def verify_graph(nodes, models, version):
    """Require acyclic ancestry and four independent measured records for every combination."""
    check(nodes.keys()==models.keys(), 'lineage must cover reviewed results')
    ancestors, seen = {}, set()
    def visit(i):
        if i in ancestors:
            return ancestors[i]
        check(i in nodes and i not in seen, 'missing parent or cycle')
        seen.add(i)
        p = nodes[i]['parents']
        check(len(p)<=2 and len(p)==len(set(p)), 'invalid parents')
        check(models[i]['protocol']==version, 'wrong version')
        older = set()
        for j in p:
            older.update(visit(j))
            older.add(j)
            check(changes(models[j],models[i]), 'unchanged branch')
            check(all(models[j][k]==models[i][k] for k in ('protocol','task','machine','cohort')),
                  'mixed evidence')
        if len(p)==2:
            base = nodes[i]['base']
            check(all(base in ancestors[j] for j in p), 'not a common baseline')
            origin = models[base]
            a,b = (changes(origin,models[j]) for j in p)
            check(a.keys().isdisjoint(b) and changes(origin,models[i])==dict(a,**b),
                  'conflicting or incomplete ablation')
        else:
            check('base' not in nodes[i], 'base on single branch')
        ancestors[i] = older
        return older
    for key in nodes:
        visit(key)


def compare_groups(nodes, models):
    groups = {}
    for k,node in nodes.items():
        if len(node['parents'])!=2:
            continue
        ids = [node['base'], *node['parents'], k]
        def interaction(system,metric):
            o,a,b,ab = (models[j]['stats'][system][metric] for j in ids)
            return ab-a-b+o
        effects = {s:{key:interaction(s,key) for key in ['error','seconds']} for s in models[k]['stats']}
        groups[k] = dict(ids=ids,effects=effects)
    return groups


def validate_proposal(item, tasks, ids, policy, models):
    check(item['type'] in ['component','method','architecture','result','benchmark'], 'invalid proposal type')
    check(item['status']=='proposal' and item['protocol']==policy['version'], 'unreviewed proposals only')
    check(item.get('task') in tasks, 'unknown task')
    task = tasks[item['task']]
    check(set(item)=={'type','status','protocol','id','tags','task','parents','target',
                      'hypothesis','test','contribution'}, 'unexpected proposal fields')
    tags = item['tags']
    check(set(tags)=={'algorithm','systems','observable'}, 'three dimensions required')
    check(isinstance(tags['algorithm'],str) and bool(tags['algorithm'].strip()),'algorithm required')
    check(tags['observable']==task['observable'], 'observable mismatch')
    selected=tags['systems']
    check(isinstance(selected,list) and selected and len(selected)==len(set(selected)) and
          set(selected)<=set(task['systems']), 'system mismatch')
    if item['type']=='result':
        check(set(selected)==set(task['systems']), 'partial benchmark result')
    check(re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9._-]{0,63}',item['id']) and item['id'] not in ids,'invalid ID')
    check(isinstance(item['parents'], list), 'invalid parents')
    check(item['parents'] or item['type'] in ('architecture','benchmark','method'), 'missing parent')
    check(len(item['parents'])<=2 and len({p['id'] for p in item['parents']})==len(item['parents']),
          'invalid parent count')
    for parent in item['parents']:
        check(parent['id'] in ids and ids[parent['id']]==parent['sha256'], 'unpinned parent')
        record = models[parent['id']]
        check(record['task']==item['task'], 'parents belong to a different task')
        if item['type']=='component':
            check(item['target'] in record['components'], 'missing stage')
    if item['type']=='result':
        check(len(item['parents'])==1, 'rerun requires one parent')
        check(tags['algorithm']==models[item['parents'][0]['id']]['variant'], 'wrong rerun method')
    for k in ['hypothesis','test','target','contribution']:
        check(isinstance(item.get(k),str) and 0<len(item[k].strip())<=3000, 'missing '+k)
    check(item['contribution'] in ('architecture','physics','accuracy','solver','benchmark'), 'contribution')
    if item['type']=='architecture':
        check(item['contribution'] in ('architecture','physics','accuracy'), 'incremental change')
    if item['type']=='benchmark':
        check(item['contribution']=='benchmark', 'expected evaluation design')


def integrate(root, data, known, load):
    policy = load(root/'benchmark/experiment.json')
    lineage = load(root/'benchmark/lineage.json')
    ref = data['reference']
    check(policy['version']==ref['version']==lineage['revision'], 'wrong evidence release')
    check(policy['id']==ref['id'] and policy['release']=='development' and policy['limits'] is None,
          'new experimental policy requires a separately reviewed release')
    models = {v['id']:v for v in data['models']}
    pins = {k:known['files']['submissions/'+k+'.json'] for k in models}
    verify_graph(lineage['nodes'],models,ref['version'])
    data.update(policy=policy, lineage=lineage['nodes'],groups=compare_groups(lineage['nodes'],models))
    for k,v in models.items():
        v['sha256']=pins[k]
        v['tags']=dict(algorithm=v['variant'], systems=sorted(v['systems']),
                       observable=data['tasks'][v['task']]['observable'])
        v['experiment']={m:experimental(case['mu'],ref['systems'][m]['scans']) for m,case in v['systems'].items()}
        v['validation']=gate(policy,ref['systems'])
        v['admission']=admission(v['validation'],{})
    data['proposals']=[]
    for path in sorted((root/'proposals').glob('*.json')):
        obj=load(path)
        check(path.stem==obj['id'], 'proposal filename')
        validate_proposal(obj,data['tasks'],pins,policy,models)
        data['proposals'].append(obj)
    return data
