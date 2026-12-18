"""Preserve published scientific versions in a proposed Git change set."""
import argparse
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FROZEN = ('contributions/', 'branching/records/', 'research/records/', 'research/plans/')


def check(base, root=ROOT):
    if not re.fullmatch('[0-9a-f]{40}', base):
        raise ValueError('Use a full base commit')
    def git(*args):
        return subprocess.check_output(['git', *args], cwd=root)
    previous = git('ls-tree','--name-only','-r','-z',base,'--',*FROZEN)
    # Compare with the checked out PR merge tree. Also reject adding undeclared
    # extra files to a frozen contribution directory.
    paths = {p.decode() for p in previous.split(b'\0') if p}
    changes = git('diff','--no-renames','--relative','--name-only','-z',base,'HEAD','--',*FROZEN)
    changed = {p.decode() for p in changes.split(b'\0') if p}
    registered = {k.rsplit('/',1)[0] for k in paths if k.endswith('/manifest.json')}
    for path in sorted(changed):
        if path in paths or '/'.join(path.split('/')[:2]) in registered:
            raise ValueError('曾发布的版本不可改写。请派生新标识并保留父版本。'+path)
    return len(paths),len(changed)


if __name__ == '__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('base')
    old,new=check(parser.parse_args().base)
    print('Frozen project files',old,'new files',new)
