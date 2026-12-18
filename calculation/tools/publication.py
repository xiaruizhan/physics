"""Stable evidence links and deploy-time commit pointers. Does not touch the work tree."""
import os
import re
import subprocess


def publication(base,data):
    rev=os.environ.get('GITHUB_SHA','')
    if not re.fullmatch('[0-9a-f]{40}',rev):
        rev='main'
    by_path={}
    records=[f"research/records/{key}.json" for key in data['research']['records']]
    contributions=[f"contributions/{v['id']}/manifest.json" for v in data['contributions']['items']]
    paths=records+contributions+[f"branching/records/{v['id']}.json" for v in data['branches']['records']]
    # The commit is evidence of source history only, never a sign-off.
    try:
        log=subprocess.check_output(['git','log','--format=:%H','--name-only','--relative','--',*paths],
            cwd=base,timeout=12,stderr=subprocess.DEVNULL,text=True)
        sha=None
        for line in log.splitlines():
            if re.fullmatch(':[0-9a-f]{40}',line):
                sha=line[1:]
            elif sha and line in paths:
                by_path.setdefault(line,sha)
    except (OSError,subprocess.SubprocessError):
        pass
    return dict(revision=rev,history=by_path,views=dict(catalog='evaluation.json',components='contributions.json',
                research='research.json',workflows='workflows.json',checks='checks.json'),hub='https://github.com/xiaruizhan/physics/tree/'+rev+'/calculation')

def workflows(base, data):
    """Publish the same immutable request that the command-line scorer accepts."""
    from contributions import prediction_template, parse, load_tree, load_blob, STORE
    catalog=data['contributions']
    items={x['id']:x for x in catalog['items']}
    forms=[]
    targets={}
    for pair in catalog['matches']:
        key=pair['task']
        task=items[key]
        rules=task['details']
        if rules['evaluator']=='manual/1':
            continue
        template=prediction_template(key,pair['implementation'])
        forms.append(template)
        if rules['evaluator']!='xas-k/1' and key not in targets:
            raw=load_blob(key,rules['reference'],load_tree(STORE/key))
            targets[key]=parse(raw)['targets']
    return dict(schema='ofp-job/1',revision=data['publication']['revision'],
                directory='calculation', forms=forms, targets=targets,
                catalog='contributions.json', rules='docs/contributions.md',
                inputs={name:'engine/inputs/'+name+'/base.inp' for name in data['reference']['systems']},
                validation=['python3 -B tools/contributions.py verify FILE.zip',
                            'python3 -B tools/contributions.py check','python3 -B tools/build.py'],
                states=['draft','pull-request','registered','replayed','independent-review'],
                submissions='https://github.com/xiaruizhan/physics/compare')
