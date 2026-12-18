"""Declarative compiler/runtime contracts. Reading a manifest never imports submitted code."""
import hashlib
from pathlib import Path
import re

from branch_runner import ROOT, check, sha


def implementations(store, read):
    """Extensions use a new identifier per release. Built-in ids cannot be shadowed."""
    result = {}
    for path in sorted((store/'implementations').glob('*.json')):
        item = read(path)
        check(isinstance(item,dict) and set(item)==set('id name stage interface language method precision '
              'maintainer source contract'.split()), '实现登记字段不完整。')
        key = path.stem
        check(re.fullmatch('[a-z][a-z0-9]{1,31}',key) and item['id']==key and
              key not in ('stock','blas','schur','seq','approved','tmp','cache','feff10'), '组件命名不合法或冲突。')
        for label in ('name','language','contract'):
            value = item[label]
            check(isinstance(value,str) and 0<len(value.strip())<=200 and value.isprintable() and
                  not any(c in value for c in '<>'), '组件描述无效。')
        check(isinstance(item['maintainer'],str) and re.fullmatch('[a-z][a-z0-9-]{0,62}',item['maintainer'])
              and (ROOT/'research/people'/(item['maintainer']+'.json')).is_file(), '维护者未登记。')
        check(item['stage']=='response' and item['interface']=='FEFF10/fms@1' and
              item['precision'] in ('complex64','complex128','mixed') and
              item['method'] in ('lu','schur','krylov','other'), '接口、数值算法或精度未登记。')
        files = item['source']
        check(type(files) is dict and 0<len(files)<=32,'需给出实现和构建文件的相对路径与摘要。')
        for name,pin in files.items():
            check(re.fullmatch('(?:[a-zA-Z0-9_-]+/)*[A-Za-z0-9_.-]+',name), '源码路径必须是方法目录内的文件。')
            file = path.parent/key/name
            check(file.is_file() and file.resolve().is_relative_to((path.parent/key).resolve()) and
                  file.resolve().is_relative_to(store.resolve()) and file.stat().st_size<=2_000_000 and
                  sha(file)==pin, '源码文件缺失、越界或与登记摘要不一致。')
        result[key] = dict(**item,sha256=sha(path))
    return result


def local_pin(extension, home):
    """Print the candidate binary pin. An operator independently reviews and saves it."""
    path = Path(home)/'.build'/extension['id']/'fms'
    check(path.is_file(), '本机尚未构建该模块。')
    return dict(manifest=extension['sha256'],binary=hashlib.sha256(path.read_bytes()).hexdigest())
