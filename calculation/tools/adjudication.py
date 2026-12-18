"""Read-only, offline scientific adjudication. Pages uses only public_checks()."""
import argparse
import json
from pathlib import Path
import sys

import contributions as c
import science

SCHEMA = 'ofp-adjudication/1'
REPOSITORY = c.ROOT.parent
SECTIONS = ('policy', 'experiment', 'contribution', 'budget')
STAGES = dict(development='仅限开发验证', replay='待独立计分', objection='有待解决的异议',
              identity='待核对复验身份', review='待同行复核', evidence='待仓外证据')
REASONS = dict(development='公开开发集不能取得科学准入，须用独立任务重新提交。',
               replay='尚无可独立重算的数值结果。', objection='存在反对或证据不足的意见。',
               identity='有复核意见尚未核实签署人和证据。', review='独立支持意见尚未覆盖全部角色。',
               policy='缺少预先登记的实验与资源门槛。', experiment='待核对独立实验和分组误差上界。',
               contribution='待核对完整计算、消融及实质性贡献。', budget='待独立复测各规模的时间、内存和失败率。')
DEPLOY = ('allScalesNonSlower', 'noCriticalRegression', 'memoryWithinBudget',
          'failureRateWithinBudget', 'strictGain')
METHOD = ('closedLoop', 'reproducible', 'testsComplete', 'ablation', 'newArchitecture',
          'newPhysics', 'meaningfulAccuracyGain')
TRUTH = {'structureConfirmed', 'sameBatchReplicates', 'heldOutSpecimensAndFacilities',
         'independentReproduction', 'intermediateNumericsCleared'}


def development(task):
    d = task['details']
    return (task['id'] == 'xas-window' or d['evaluator'] == 'xas-k/1'
            or d['protocol'] == 'XAS-K/0.2.0'
            or d['reference']['sha256'] == '0bbfbf502591dfafbed4dcf1d6e7b317026f1716fec0275837e89453d0dd0270'
            or task['contract']['conditions'].get('release') == 'development')


def public_checks(data):
    """Public registry projection. No disk access, trust store, or promotion."""
    entries = {x['id']: x for x in data['items']}
    checks = {}
    for row in data['results']:
        key = row['id']
        reviews = [x for x in data['reviews'] if x['result'] == key]
        pending = [x['id'] for x in reviews if not x['authenticated']]
        objections = [x['id'] for x in reviews if x['verdict'] != 'support']
        supported = {x['role'] for x in reviews if x['authenticated'] and x['verdict'] == 'support'}
        missing = [x for x in c.REVIEW_ROLES if x not in supported]
        dev = development(entries[row['task']])
        replayed = row['status'] == 'replayed'
        conditions = dict(development=dev, replay=not replayed, objection=objections,
                          identity=pending, review=missing)
        blocked = [k for k, v in conditions.items() if v]
        stage = blocked[0] if blocked else 'evidence'
        blockers = [*blocked, *SECTIONS]
        checks[key] = dict(stage=stage, label=STAGES[stage], development=dev, replayed=replayed,
                           reviewed=len(supported), required=len(c.REVIEW_ROLES), missingReviews=missing,
                           unverified=pending, objections=objections, blockers=blockers,
                           reasons=[REASONS[k] for k in blockers], scientific=False, application=False)
    return checks


def ref(item):
    # Registry items also contain presentation fields. Never hash those fields.
    return dict(id=item['id'], sha256=item['sha256'])


def subject(data, key):
    entries = {v['id']: v for v in data['items']}
    item = entries.get(key)
    c.require(item and item['kind'] == 'result', '找不到该结果。')
    return entries, item, entries[item['details']['task']['id']]


def draft(data, key, maintainer):
    """A blank external checklist. The template itself authenticates nothing."""
    c.require(c.person(maintainer), '缺少维护者身份。')
    entries, item, task = subject(data, key)
    identities = []
    for r in data['reviews']:
        if r['result'] == key:
            entry = entries[r['id']]
            identities.append(dict(review=ref(entry), reviewer=r['reviewer'], role=r['role'],
                                   commit=r['attestation'], subject=ref(item),
                                   evidence=entry['details']['evidence']['sha256'], verified=False))
    return dict(schema=SCHEMA, maintainer=maintainer, subject=ref(item), task=ref(task),
                identities=identities, **dict.fromkeys(SECTIONS))


def read_external(file):
    path = Path(file)
    resolved = path.resolve(strict=True)
    c.require(not resolved.is_relative_to(REPOSITORY.resolve())
              and not path.absolute().is_relative_to(REPOSITORY.resolve()) and not path.is_symlink()
              and resolved.is_file() and resolved.stat().st_nlink == 1
              and 0 < resolved.stat().st_size <= c.MAX_FILE, '仅接受仓库外的独立普通记录。')
    return resolved.read_bytes()


def sections(path, record):
    result = {}
    for kind in SECTIONS:
        pointer = record[kind]
        if pointer is None:
            continue
        c.keys(pointer, 'path sha256')
        name = c.relative(pointer['path'])
        c.require(len(name.parts) == 1, '附件须与核验清单同目录。')
        body = read_external(path.parent / name.name)
        c.require(pointer['sha256'] == c.sha(body), '附件摘要不符 ' + kind)
        envelope = c.parse(body)
        if kind in ('experiment', 'budget'):
            c.keys(envelope, 'kind subject data policySHA256')
            c.require(record['policy'] and envelope['policySHA256'] == record['policy']['sha256'],
                      '预先登记的阈值版本不符。')
        else:
            c.keys(envelope, 'kind subject data')
        expected = record['task'] if kind == 'policy' else record['subject']
        c.require(envelope['kind'] == kind and envelope['subject'] == expected
                  and type(envelope['data']) is dict, '附件未绑定该对象 ' + kind)
        result[kind] = envelope['data']
    return result


def stakeholders(entries, item):
    """Follow the registered method, inputs, ancestors, task and active node bindings."""
    todo = [item]
    tags = item['tags']
    for entry in entries.values():
        if ((entry['kind'] == 'system' and entry['details']['name'] in tags['systems']) or
                (entry['kind'] == 'observable' and entry['details']['name'] == tags['observable'])):
            todo.append(entry)
    seen, names = set(), set()
    while todo:
        current = todo.pop()
        if current['id'] in seen:
            continue
        seen.add(current['id'])
        names.update(v.casefold() for v in current['roles'])
        d = current['details']
        refs = current['parents'] + list(d.get('bindings', {}).values())
        refs += [d[k] for k in ('implementation', 'architecture', 'method', 'task', 'baseline') if d.get(k)]
        todo.extend(entries[p['id']] for p in refs)
    return names


def verify_identities(record, expected, conflicts, entries, store):
    known = {i['review']['id']: i for i in expected['identities']}
    c.require(type(record['identities']) is list, '需要逐条核对身份。')
    verified = {}
    for identity in record['identities']:
        c.keys(identity, 'review reviewer role commit subject evidence verified')
        c.keys(identity['review'], 'id sha256')
        key = identity['review']['id']
        c.require(c.slug(key) and key in known and type(identity['verified']) is bool
                  and dict(identity, verified=False) == known.pop(key), '复核身份、角色、签署、结果或证据不匹配。')
        if not identity['verified']:
            continue
        c.require(identity['commit'] and identity['reviewer'].casefold() not in conflicts,
                  '缺少固定签署提交或存在利益冲突。')
        payload = c.load_blob(key, entries[key]['details']['evidence'], c.load_tree(Path(store)/key))
        proof = c.parse(payload)
        c.require(c.sha(payload) == identity['evidence'] and type(proof) is dict and proof,
                  '已核对的复验必须提供独立且非空的 JSON 证据。')
        verified[identity['review']['sha256']] = dict(reviewer=identity['reviewer'], role=identity['role'],
            commit=identity['commit'], subject=identity['subject']['sha256'])
    return verified


def experiment_gate(task, materials, dev):
    policy, experiment = materials.get('policy'), materials.get('experiment')
    if not policy or not experiment:
        return dict(accepted=False, reasons=['missingIndependentBounds'])
    c.keys(policy, 'release protocol registeredBeforeRun quantile required limits resources')
    c.keys(experiment, 'cohort independentTruth bounds')
    reasons = []
    if policy['protocol'] != task['details']['protocol'] or policy['registeredBeforeRun'] is not True:
        reasons.append('unregisteredProtocol')
    if not c.pin(experiment['cohort']) or experiment['cohort'] == task['details']['reference']['sha256']:
        reasons.append('noIndependentCohort')
    systems = task['tags']['systems']
    truth, bounds = experiment['independentTruth'], experiment['bounds']
    metrics, limits = policy['required'], policy['limits']
    c.require(type(truth) is dict and type(metrics) is list and all(c.clean(m) for m in metrics)
              and len(metrics) == len(set(metrics)), '实验检查或指标格式错误。')
    for table in (limits, bounds):
        c.require(type(table) is dict and all(type(v) is dict for v in table.values()), '每套体系须分别列出各指标。')
        if set(table) != set(systems) or any(set(v) != set(metrics) for v in table.values()):
            reasons.append('incompleteCoverage')
    release = 'development' if dev else policy['release']
    if (task['details']['evaluator'] == 'xas-k/1' or task['tags']['observable'] == '吸收谱 μ(E)'
            or task['details']['protocol'].startswith('XAS-K/')):
        gate = science.gate(dict(policy, release=release, independentTruth=truth), systems, bounds)
        reasons.extend(gate['reasons'])
    else:
        # A scalar or vector task must not be certified by invented XAS edge metrics.
        if release != 'independent':
            reasons.append('development')
        if policy['quantile'] != .95 or 'mae' not in metrics:
            reasons.append('incompleteProtocol')
        reasons.extend(k for k in sorted(TRUTH.union(truth)) if truth.get(k) is not True)
        for system in systems:
            for metric in metrics:
                bound = bounds.get(system, {}).get(metric)
                limit = limits.get(system, {}).get(metric)
                if not (c.finite(bound) and c.finite(limit) and 0 <= bound <= limit):
                    reasons.append(system + '/' + metric)
    return dict(accepted=not reasons, reasons=list(dict.fromkeys(reasons)))


def budget_checks(item, materials, comparison):
    fail = dict(complete=False, **dict.fromkeys(DEPLOY, False))
    if not materials.get('policy') or not materials.get('budget'):
        return fail
    limits, budget = materials['policy']['resources'], materials['budget']
    c.keys(budget, 'baseline paired noCriticalRegression scales')
    rows = budget['scales']
    if (not item['details']['baseline'] or budget['baseline'] != item['details']['baseline']
            or budget['paired'] is not True or type(rows) is not dict or type(limits) is not dict
            or not rows or set(rows) != set(limits)):
        return fail
    passed = dict(complete=True, **dict.fromkeys(DEPLOY, True))
    passed['noCriticalRegression'] = budget['noCriticalRegression'] is True
    passed['strictGain'] = False
    for name, row in rows.items():
        c.keys(row, 'seconds baselineSeconds memoryMiB failureRate')
        cap = limits[name]
        c.keys(cap, 'memoryMiB failureRate')
        if not (all(c.finite(v) for v in [*row.values(), *cap.values()])
                and min(row['seconds'], row['baselineSeconds'], row['memoryMiB'], cap['memoryMiB']) > 0
                and 0 <= row['failureRate'] <= 1 and 0 <= cap['failureRate'] <= 1):
            return fail
        passed['allScalesNonSlower'] &= row['seconds'] <= row['baselineSeconds']
        passed['strictGain'] |= row['seconds'] < row['baselineSeconds']
        passed['memoryWithinBudget'] &= row['memoryMiB'] <= cap['memoryMiB']
        passed['failureRateWithinBudget'] &= row['failureRate'] <= cap['failureRate']
    if comparison and comparison['comparable'] and 'seconds' in comparison['regressions']:
        passed['allScalesNonSlower'] = False
    return passed


def adjudicate(record_file, maintainer, store=c.STORE):
    """Offline recommendation only. The trusted caller supplies the external record and identity."""
    path = Path(record_file)
    record = c.parse(read_external(path))
    c.keys(record, 'schema maintainer subject task identities policy experiment contribution budget')
    c.keys(record['subject'], 'id sha256')
    c.require(record['schema'] == SCHEMA and record['maintainer'] == maintainer
              and c.slug(record['subject']['id']), '版本或仓外维护者不匹配。')
    key = record['subject']['id']
    raw = c.registry(store)
    expected = draft(raw, key, maintainer)
    entries, item, task = subject(raw, key)
    c.require(all(record[k] == expected[k] for k in ('subject', 'task')), '结果或任务摘要不匹配。')
    involved = stakeholders(entries, item)
    c.require(maintainer.casefold() not in involved
              and all(i['reviewer'].casefold() != maintainer.casefold() for i in expected['identities']),
              '维护者不能是利益相关者或本轮复核人。')
    identities = verify_identities(record, expected, involved, entries, store)
    data = c.registry(store, verified=identities)
    c.require(draft(data, key, maintainer) == expected, '核对期间版本发生变化。')
    result = next(r for r in data['results'] if r['id'] == key)
    state = public_checks(data)[key]
    inputs = sections(path, record)
    reasons = [k for k in state['blockers'] if k not in inputs]
    independent = experiment_gate(task, inputs, state['development'])
    merit = inputs.get('contribution', {})
    if merit:
        c.keys(merit, 'rationale ' + ' '.join(METHOD))
        c.require(c.clean(merit['rationale'], 2000) and all(type(merit[k]) is bool for k in METHOD),
                  '实质贡献判断需要理由和逐项结论。')
    resources = budget_checks(item, inputs, result['comparison'])
    roles_ok = not (state['unverified'] or state['missingReviews'] or state['objections'])
    evidence = dict(merit, **resources, independentReviewer=roles_ok)
    decision = science.admission(independent, evidence)
    blocked = list(dict.fromkeys([*reasons, *independent['reasons'], *decision['missing']]))
    # A verified budget is a separate deployment obligation. Scientific novelty can be slower.
    if not resources['complete'] and 'budget' not in blocked:
        blocked.append('incompleteBudget')
    scientific = decision['admitted'] and not blocked
    deployment = [k for k in DEPLOY if not resources[k]]
    application = scientific and decision['production'] and not deployment
    return dict(schema=SCHEMA, subject=record['subject'], task=record['task'],
                recordSHA256=c.digest(record), recommendationOnly=True,
                review={k:state[k] for k in ('reviewed','required','missingReviews','unverified','objections')},
                experiment=independent, admission=dict(admitted=scientific, production=application,
                                                        missing=blocked), resources=resources,
                blockers=blocked, applicationBlockers=list(dict.fromkeys(blocked + deployment)),
                scientific=scientific, application=application)


def cli():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest='action', required=True)
    actions.add_parser('public')
    new = actions.add_parser('draft')
    new.add_argument('result')
    new.add_argument('--maintainer', required=True)
    check = actions.add_parser('check')
    check.add_argument('record', type=Path)
    check.add_argument('--maintainer', required=True)
    args = parser.parse_args()
    if args.action == 'public':
        return public_checks(c.registry())
    if args.action == 'draft':
        return draft(c.registry(), args.result, args.maintainer)
    return adjudicate(args.record, args.maintainer)


if __name__ == '__main__':
    try:
        print(json.dumps(cli(), ensure_ascii=False, indent=2, allow_nan=False))
    except (OSError, ValueError, KeyError, TypeError, OverflowError) as exc:
        print(json.dumps(dict(error=str(exc)), ensure_ascii=False), file=sys.stderr)
        raise SystemExit(2)
