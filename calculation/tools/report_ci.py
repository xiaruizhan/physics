"""Condensed, safe PR job summary for readers and reviewers."""
import json
from pathlib import Path
root=Path(__file__).resolve().parents[1]
data=json.loads((root/'dist/calculation/evaluation.json').read_text())
c=data['contributions']
print('## Calculation · 评测重放')
print('声明',len(c['items']),'项，兼容组合',len(c['matches']),'对，不匹配',len(c['incompatible']),'对。')
print('以下结果仅为已有证据的指标核验。独立实验复验与应用准入另行评审。')
print('\n| 贡献 | 任务 | 重放 | MAE | 秒 | MiB |\n|---|---|---|---:|---:|---:|')
for item in c['results']:
    values=[item['metrics'][k] for k in ['mae','seconds','memoryMiB']]
    print('|',item['id'],'|',item['task'],'|',item['status'],'|',' | '.join('—' if v is None else f'{v:.6g}' for v in values),'|')
print('\n### 计算分支')
for r in data['branches']['records']:
    print('-',r['id'],len(r['trials']),'次整链，',r['decision']['status'])
for item in c['incompatible']:
    print('-',item['task'],item['implementation'],'契约不兼容。')
