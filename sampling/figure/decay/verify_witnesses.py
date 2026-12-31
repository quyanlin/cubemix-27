"""Replay the figure data from independent, compressed solution lists.

Run from sampling/figure. Add --slots for the C++20 prefix check.
Each list is checked against a digest of the original uncompressed bytes.
"""
import lzma, os, shutil
import argparse,bisect,csv,itertools,random,subprocess,sys,tempfile
from collections import Counter
from hashlib import sha256
from pathlib import Path
import numpy as np
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'src'))
import audit as A
from check_piece_scores import uniform

D=root/'decay/numerical'
def rng(stem):
    return random.Random(int((D/(stem+'.seed')).read_text(),16))
def saved(stem):
    with np.load(D/(stem+'.npz'),allow_pickle=False) as src:return dict(src)
def axis_pairs(w):
    axes=[(v-65)//6 for v in w]
    return sum(a==b for a,b in zip(axes,axes[1:]))
def probability(p):
    prior=-1
    q=1.
    for c in p:
        f=(c-65)//3
        if prior//2==f//2:
            assert prior%2==0 and f==prior+1
            q*=5/16
        else:
            if prior<0:q/=3
            else:
                q/=2
                if prior%2==0:q*=11/16
            q*=(13 if f%2 else 19)/32
        q/=3
        prior=f
    return q
def credited(prefix,values):
    if values and values[0].startswith(b'!'):
        assert len(values)==65537
        return []
    if not prefix or len(values)<2:return values
    budget=768.
    keep=[]
    for w in sorted(values):
        cost=(9/4)**axis_pairs(prefix[-1:]+w)
        if cost<=budget:
            keep.append(w)
            budget-=cost
    return keep
def verify_solutions(state,prefix,sol,stats):
    v=A.apply(state,prefix)
    # One cube can reach the count cutoff at several distinct lengths.
    # A bare cutoff flag repeats in that case, but no solution may repeat.
    flags=sol.count(b'!')
    assert len(set(sol))==len(sol)-max(0,flags-1)
    for w in sol:
        if w.startswith(b'!'):
            stats['caps']+=1
            continue
        assert A.apply(v,w)==A.ID
        assert A.reduce(prefix+w)==prefix+w
        stats['checked']+=1
        yield w
def short(state,sol,h,stats):
    count=Counter((len(w),axis_pairs(w)) for w in verify_solutions(state,b'',sol,stats))
    lengths=Counter()
    for (l,t),v in count.items():lengths[l]+=v
    assert sum(k==65536 for k in lengths.values())==sum(x.startswith(b'!') for x in sol)
    for l,t in count:
        if lengths[l]==65536:count[l,t]=0
    assert +count==Counter({tuple(q):int(h[tuple(q)]) for q in np.argwhere(h)})
def roots(z,name):
    a=saved(name);k=int(name[1:])
    r=rng('roots'+str(k))
    stats=Counter()
    with z.open(name+'.out') as data:
        for x,h,row in zip(a['x'],a['h'],data,strict=True):
            tag,*sol=row.rstrip(b'\n').split(b',')
            assert x==uniform(r.randrange) and tag==x+b':'+str(k).encode()+b'/*'
            short(A.sticker_state(x),sol,h,stats)
    print(name,len(a['x']),dict(stats),flush=True)
def packets(z,name):
    a=saved(name if name!='extra' else 'boost')
    e=saved('extension')
    n=len(a['x']) if name!='extra' else len(e['x'])
    assert np.array_equal(e['x'],saved('boost')['x'][:len(e['x'])])
    r=rng(name)
    old=e['old']
    new=e['new']
    if name=='extra':
        with (D/'extension-checks.csv').open(newline='') as g:checks=list(csv.DictReader(g))
        assert len(checks)==8
        nr=len(checks)
        assert not np.any(new%nr)
        plan=new//nr
        full=np.zeros_like(e['raw'])
    else:
        plan=old[:21]*(8 if name=='boost' else 1);nr=1
        full=np.zeros_like(a['z'])
    last=list(itertools.accumulate(plan.tolist()))
    stats=Counter()
    with z.open(name+'.in') as inputs,z.open(name+'.out') as outputs:
        for j in range(nr):
            block=np.zeros_like(full) if name=='extra' else full
            lines=list(itertools.islice(inputs,n))
            assert len(lines)==n
            digest=sha256(b''.join(lines))
            for i,line in enumerate(lines):
                x=a['x'][i]
                y,seed,depth,lo,hi,*alloc=line.split()
                assert x==y
                if name!='extra':assert x==uniform(r.randrange)
                assert int(seed)==r.getrandbits(64)
                assert list(map(int,alloc))==plan.tolist()
                assert (int(depth),int(lo),int(hi))==(15,0,0 if j else 18)
                output=next(outputs)
                digest.update(output)
                cube,rootrow,*rest=output.rstrip(b'\n').split(b':')
                assert cube==x
                state=A.sticker_state(x)
                tag,*sol=rootrow.split(b',')
                assert tag==b'*'
                short(state,sol,a['h'][i] if not j else np.zeros((19,10)),stats)
                prev=-1
                for row in rest:
                    label,*solutions=row.split(b',')
                    index,u=label.split(b'/')
                    slot=int(index)
                    assert prev<slot<last[-1]
                    prev=slot
                    t=bisect.bisect_right(last,slot)
                    assert len(u)==19+t-15
                    weight=1./probability(u)
                    if name!='extra':weight/=plan[t]
                    for suffix in verify_solutions(state,u,solutions,stats):
                        assert len(suffix)==15
                    for suffix in credited(u,solutions):
                        block[i,t,axis_pairs(u+suffix)]+=weight
                        stats['credited']+=1
                    stats['records']+=1
            if name=='extra':
                assert digest.hexdigest()==checks[j]['sha256_plan_and_records']
                assert int(checks[j]['batch'])==1+j
                batch=e['packets'][j]
                assert np.max(abs(block-batch)/np.maximum(1.,batch))<2.e-12
                full+=block
        assert not inputs.read(1) and not outputs.read(1)
    target=e['raw'] if name=='extra' else a['z']
    worst=np.max(abs(full-target)/np.maximum(1.,target))
    assert worst<2.e-12
    print(name,n*nr*sum(plan),'draws',dict(stats),'worst scaled difference',worst,flush=True)
def plant_draws(shorter,total):
    end=39 if shorter else 52
    r=rng('verify' if shorter else 'audit52')
    types=[];cumulative=[];s=0
    for (l,d),num in A.series(end).items():
        if not shorter and l<19:continue
        count=max(num[t]*18**(end-t) for t in range(16,end+1))*A.number(l,d)
        if count:
            s+=count
            types.append((l,d));cumulative.append(s)
    for _ in range(total):
        l,d=types[bisect.bisect_right(cumulative,r.randrange(s))]
        doubles=set(r.sample(range(l-d),d))
        w=bytearray();a=-1
        for j in range(l-d):
            a=r.randrange(3) if a<0 else (a+1+r.randrange(2))%3
            offset=65+6*a
            if j in doubles:w.extend([offset+r.randrange(3),offset+3+r.randrange(3)])
            else:w.append(offset+r.randrange(6))
        yield bytes(w)
def omitted(z):
    data=saved('omitted')
    found=[];stats=Counter()
    for key,total in [('verify15',98304),('audit52',262144)]:
        earlier=key=='verify15'
        with z.open(key+'.word') as w,z.open(key+'.out') as a:
            for i,(raw,record,trial) in enumerate(zip(w,a,plant_draws(earlier,total),strict=True),1):
                original=raw.rstrip(b'\n')
                assert original==trial
                if earlier and len(trial)>18:continue
                x,query=record.rstrip(b'\n').split(b':')
                tag,*values=query.split(b',')
                depth,p=tag.split(b'/')
                state=A.sticker_state(x)
                assert A.apply(state,original)==A.ID
                assert int(depth)==(len(original) if earlier else 15)
                assert original[:-int(depth)]==p if int(depth)>0 else original==p==b''
                for v in verify_solutions(state,p,values,stats):assert len(v)==int(depth)
                if original[len(p):] not in credited(p,values):
                    found.append((x,i,len(original),axis_pairs(original)))
        if earlier:assert len(found)==int(data['k'])
    assert len(found)==1399
    with z.open('omitted.out') as answers:
        for item,x,h,desc,row in zip(found,data['x'],data['h'],data['a'],answers,strict=True):
            assert item==(x,*desc)
            tag,*solutions=row.rstrip(b'\n').split(b',')
            assert tag==x+b':18/*'
            short(A.sticker_state(x),solutions,h,stats)
    print('Recovery trials 98,304 and 262,144. All omitted indices and states agree.',dict(stats),flush=True)

def slots(z):
    with tempfile.TemporaryDirectory() as name:
        temp=Path(name)
        out=temp/'verify'
        subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++20',str(root/'decay/check_slots.cpp'),'-o',str(out)],check=True)
        for stem in ('main','boost','extra'):
            x,y=[z.extract(stem+ext,temp) for ext in ('.in','.out')]
            subprocess.run([str(out),str(x),str(y)],check=True)
class Records:
    """Read one XZ stream at a time. Only the optional C++ check needs plain files."""
    def __init__(self, directory):
        self.directory = directory
        self.names = set()
        for line in (directory / 'SHA256SUMS').read_text().splitlines():
            expected, name = line.split('  ', 1)
            if name in self.names or not name or name in {'.', '..'} or Path(name).name != name:
                raise ValueError("Invalid file name in witness manifest")
            self.names.add(name)
            h = sha256()
            with self.open(name) as f:
                for chunk in iter(lambda: f.read(1 << 20), b''):
                    h.update(chunk)
            if h.hexdigest() != expected:
                raise ValueError("Uncompressed records failed verification in " + name)
        assert len(self.names) == 13
        print("Verified all 13 uncompressed witness files.", flush=True)

    def open(self, name):
        if name not in self.names:
            raise ValueError("No digest for " + name)
        return lzma.open(self.directory / (name + '.xz'), 'rb')

    def extract(self, name, dest):
        with self.open(name) as source, (dest / name).open('xb') as output:
            shutil.copyfileobj(source, output, 1 << 20)
        return dest / name


def run():
    options = argparse.ArgumentParser(description=__doc__)
    options.add_argument('--slots', action='store_true',
                         help='also reconstruct the prefix draws using C++20')
    args = options.parse_args()
    if not __debug__:
        raise RuntimeError('Enable assertions')
    z = Records(root / 'witnesses')
    for a in ('s17', 's18'):
        roots(z, a)
    for a in ('main', 'boost', 'extra'):
        packets(z, a)
    omitted(z)
    if args.slots:
        slots(z)


if __name__ == '__main__':
    run()
