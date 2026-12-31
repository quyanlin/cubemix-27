"""Check independent C++ reconstruction against the Python observations.

Pass the console log and the output directory of recheck_extension.cpp.
The two readers use different cube representations and walk recurrences.
All denominators, including those in the two SE comparisons, are exact.
"""
from fractions import Fraction as F
from pathlib import Path
import argparse,json,re
from replay_extension import LOW,UP,OLD
from precision_readout import history,HERE
if not __debug__: raise RuntimeError("Use ordinary Python")

def compare(log,folder,old=False):
    rows=log.read_text().splitlines()
    if not old:
        table=json.loads((HERE/'moments.json').read_text())
        cert=json.loads((HERE/'joint.json').read_text())
    for key in (LOW,UP):
        exact=history(key,0,True)[0][-1] if old else table[key][-1]
        line=[r for r in rows if r.startswith('MOMENTS '+key+' ')][-1]
        _,_,n,s,ss=line.split()
        assert int(n)==exact['n'] and F(s)==F(exact['sum']) and F(ss)==F(exact['sum_of_squares'])
        n=int(n)
        assert (n*F(ss)-F(s)**2)/(n*n*(n-1))==F(exact['SE_squared'])
        scores=(folder/(key+'.txt')).read_bytes()
        assert scores==((OLD if old else HERE)/(key+'.txt')).read_bytes()
        assert scores.count(b'\n')==n
        print(key,'matched all observations, exact mean and squared SE',n)
        if not old:
            name='primary26' if key==LOW else 'follow27'
            s=[r for r in rows if r.startswith(name+' n=')][-1]
            a,b,m=map(int,re.search(r'in \[(\d+),(\d+)\] peak_floor_at_least=(\d+)',s).groups())
            q=cert['at_one_quarter'][key]
            assert a<=b and b>=q['last'] and m>=q['peak']
            assert m<10*cert['peak']['required_per_side'] or q['peak']>=10*cert['peak']['required_per_side']
            endpoint='lower26' if key==LOW else 'upper27'
            r=[x for x in rows if x.startswith(endpoint+' n=')][-1]
            t=F(re.search(r' t=([^ ]+)',r)[1])
            assert t==F(cert['peak'][key]['bound'])
            assert int(re.search(r'peak_floor_at_least=(\d+)',r)[1])>=cert['peak']['required_per_side']
            print(key,'also passed independent inversion check at',cert['peak'][key]['bound'])

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('log',type=Path)
    p.add_argument('directory',type=Path)
    p.add_argument('--old',action='store_true')
    a=p.parse_args()
    compare(a.log,a.directory,a.old)
