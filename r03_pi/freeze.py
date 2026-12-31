"""Guard against incidental writes; these are local checks, not signatures."""
import hashlib
import json
import os
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
LOCK = HERE / 'baseline.json'


def fingerprint(p):
    s = p.lstat()
    if p.is_symlink():
        data = os.readlink(p).encode()
    else:
        data = p.read_bytes()
    return [s.st_size, s.st_mode, s.st_mtime_ns, hashlib.blake2b(data, digest_size=24).hexdigest()]


def frozen():
    return {str(p.relative_to(ROOT)): fingerprint(p) for p in sorted(ROOT.rglob('*'))
            if HERE not in p.parents and '.git' not in p.parts and
            (p.is_symlink() or p.is_file()) and not p.name.startswith('.env')}


def check():
    old = json.loads(LOCK.read_text())
    if not old or old != frozen():
        raise ValueError('baseline modified')
    return len(old)


if __name__ == '__main__':
    if sys.argv[1:] == ['init']:
        with LOCK.open('x') as f:
            json.dump(frozen(), f, indent=1)
        LOCK.chmod(0o444)
    print('protected files:', check())
