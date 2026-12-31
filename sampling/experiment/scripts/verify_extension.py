"""Verify the reported SEs, prescribed stopping points and confidence statements.

Run from the package directory with python3 -B scripts/verify_extension.py.
Add --quick to start at the saved observations. No solver is invoked.
"""
import argparse,json,sys
from pathlib import Path
from fractions import Fraction as F
from replay_extension import files,verify,replay,LOW,UP,d_slice,DIR,basepath
from precision_readout import run as readout
from joint_bounds import run as intervals
import fresh_change
import consistency
if not __debug__:raise RuntimeError('Use ordinary Python, without -O.')

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--quick',action='store_true')
    p.add_argument('--unpacked-run',action='store_true',help=argparse.SUPPRESS)
    args=p.parse_args()
    if not args.unpacked_run:verify('SHA256SUMS')
    files()
    for name in sorted(Path('.').glob('*-*.sha256')):verify(name)
    table=json.loads(Path('precision/moments.json').read_text())
    nl=len(table[LOW][-1]['batches'])-4
    nu=len(table[UP][-1]['batches'])-2
    assert nl>=0 and nu>=0
    lt=list('abcd')+[f'l{i+1:02d}' for i in range(nl)]
    ut=list('bc')+[f'u{i+1:02d}' for i in range(nu)]
    assert table[LOW][-1]['batches']==lt and table[UP][-1]['batches']==ut
    assert table[LOW][-1]['n']==104448+2048*nl
    assert table[UP][-1]['n']==4608+64*nu
    for j,tag in enumerate(ut[2:]):
        d_slice(tag)
        part=(DIR/tag/'primary26-check-only.txt').read_bytes()
        raw=(DIR/'d'/'primary26.txt').read_bytes().splitlines(keepends=True)
        assert b''.join(raw[512*j:512*(j+1)])==part
    if not args.quick:
        for tag in lt+ut[2:]:replay(tag)
        consistency.verify(['a']+ut)
    result=readout(nl,nu)
    assert result==table
    bound=intervals()
    assert bound==json.loads(Path('precision/joint.json').read_text())
    for key,score in [(LOW,'H'),(UP,'V')]:
        article=json.loads(Path(f'precision/article-{key}.json').read_text())
        exact=table[key][-1]
        for j in ('n','sum','sum_of_squares','SE_squared'):assert exact[j]==article[score][j]
        assert F(exact['SE_squared'])<=F(18,10000)**2
    if not args.quick:fresh_change.main()
    print('Precision and threshold checks passed.')
if __name__=='__main__':main()
