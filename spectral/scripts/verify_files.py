"""Verify SHA-256 manifests with the standard library. Run at the project root."""
from pathlib import Path
from hashlib import sha256
import sys

def verify(path):
    paths=set()
    for line in Path(path).read_text().splitlines():
        expected,name=line.split('  ',1)
        if name in paths or len(expected)!=64:
            raise ValueError(f"Malformed manifest row {line!r}")
        paths.add(name)
        h=sha256()
        with open(name,'rb') as f:
            for block in iter(lambda:f.read(1048576),b''):
                h.update(block)
        if h.hexdigest()!=expected:
            raise ValueError(f"Checksum mismatch for {name}")
    if not paths:raise ValueError(f"Empty manifest {path}")
    print(f"Checked {len(paths)} files against {path}.")

if __name__=='__main__':
    for path in sys.argv[1:] or ['results/confirm/design.sha256','results/focus/design.sha256']:
        verify(path)
