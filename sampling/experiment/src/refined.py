#!/usr/bin/env python3
"""Independent exact readout of the follow-up protocol (Python standard library).
Run from the project root. This does not invoke a solver or an eigensolver."""
import argparse
import collections
from fractions import Fraction as F
import functools
import itertools
import math
from pathlib import Path
import statistics
import audit as A
if not __debug__:raise RuntimeError('Do not use -O')
VECTORS=Path('results/focus/vectors.txt')
M=8
REPEATS=4
CHEAP=4
U=100000
SCALE=2**40
# Fractions of one thousand. The test uses a mixture with equal weights.
UP=(40,80,120,160,200,250,300,350,400,460,520,580,640,700,760,820,880,940,1000)
DOWN=(4,8,12,16,20,24,30,36,42,48,56,64,72,80,90)
def features(perm):
    return [24*c+(e-24) for c in perm[:24] for e in perm[24:]]
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def cost(l,b,i):
    if l<=16:return 84 if i==0 else 78
    if l==17:return (34,41,60,85)[min(b,3)]-(4 if i else 0)
    if l==18:return (24,32,36,42,54,70)[min(b,5)]
    return ((32,27,25,24,22,21,21,21),(32,29,28,27,25,25,24,24))[i][l-19]
def mass(n,l,b):return A.COEF[l,b][n]
@functools.lru_cache(None)
def ratio(i,l,b):
    return F(mass(26+i,l,b),18**i*mass(26,l,b))
def prior(i):
    return F(sum(A.number(l,b)*mass(26+i,l,b)*cost(l,b,i)
                 for l in range(27) for b in range(1+l//2)),100*18**(26+i))
PRED=tuple(prior(i) for i in range(2))
WX=((170,80,64,45),(181,88,70,50))
WY=((177,95,91,70),(201,107,101,83))
def linear(x,y):return F(dot(x,y),10000*SCALE)
class Scores:
    def __init__(self):
        terms=[[] for _ in range(4)]
        for row in VECTORS.read_text().splitlines():
            i,d,*v=map(int,row.split())
            assert 0<=i<4 and len(v)==576 and d>0
            terms[i].append((d,v))
        self.pair=[]
        step=[features(A.TURN[m][:48]) for m in A.TURN]
        meansX=[];meansY=[];bounds=[]
        for group in terms:
            assert 1<=len(group)<=2
            # The matrix entries are integral. No approximation is invoked
            # to center the linear scores under either of the two laws.
            K=[[0]*576 for _ in range(576)]
            qx=qy=lim=0
            for d,v in group:
                lim+=d*dot(v,v)
                qy+=d*sum(v)**2
                w=v
                for _ in range(26):
                    w=[sum(w[j] for j in row) for row in zip(*step)]
                qx+=d*dot(v,w)
                for a,k in zip(v,K):
                    for j,b in enumerate(v):k[j]+=a*b*d
            self.pair.append(K)
            meansX.append(F(qx,18**26));meansY.append(F(qy,576));bounds.append(lim)
        self.means=[linear(WX[i],meansX)-linear(WY[i],meansY) for i in range(2)]
        for i in range(2):
            maxcost=max(ratio(i,l,b)*cost(l,b,i)/100 for l in range(27) for b in range(1+l//2))
            low=-1-maxcost+PRED[i]-linear(WX[i],bounds)-linear(WY[i],bounds)+self.means[i]
            assert 1+F(max(DOWN),1000)*(low-F(32,100))>0
        assert 1+F(max(UP),1000)*(F(18,100)-F(114,100))>0
    def __call__(self,state):
        perm=features(state)
        return tuple(sum(k[j] for k,j in zip(K,perm)) for K in self.pair)
@functools.lru_cache(None)
def tables():return Scores()

def clip(x,cap=U):return min(cap,max(0,x))
def cheap(t,i):
    a,y=((28700,(1390,736,637,542)),(24300,(1290,674,578,486)))[i]
    return clip(a-dot(y,t)//SCALE,75000)
class Root:
    def __init__(self,row,expect):
        rec=A.parse_root(row,expect)
        self.x,self.state=rec[:2];self.bs=rec[6]
        self.f=tables()(self.state)
        short=[0,0];long=[0,0];count=0
        for w in row.split(b',')[1:]:
            k=A.types(w);z=short if k[0]<18 else long
            count+=int(k[0]==18)
            for i in [0,1]:z[i]+=A.G*mass(26+i,*k)
        self.root=[];self.h=[];self.pos=[]
        for i in (0,1):
            den=18**(26+i)
            q=F(short[i]+long[i],den)
            score=F(115000*short[i]+108000*long[i],den)+900*count+F(dot([1100,530,450,340],self.f),SCALE)
            self.root.append(q)
            self.pos.append(int(score>=(43000,35000)[i]))
            self.h.append(clip((46000,38700)[i]-math.floor(score),75000))
    def side(self):
        # Same side for both times, determined before any prefix query.
        return 1 if self.h[1]<8500 else -1
def lows(x,y,word):
    l,b=A.types(A.reduce(word))
    for i in (0,1):
        yield (ratio(i,l,b)*(x.pos[i]-F(cost(l,b,i),100))-y.pos[i]+PRED[i]
               -linear(WX[i],x.f)+linear(WY[i],y.f)+tables().means[i])
def read_packet(r,ext,output,counter):
    a,*requests=ext.split()
    x,*packets=output.split(b':')
    assert a==x==r.x and len(requests)==len(packets)==sum(r.bs)
    assert len(set(requests[:r.bs[0]]))==r.bs[0]
    total=r.root.copy()
    h=0
    for j,B in enumerate(r.bs,1):
        for _ in range(B):
            p,*suf=packets[h].split(b',')
            assert requests[h]==p and len(p)==j and len(set(suf))==len(suf)
            h+=1
            inv=A.iq(*A.types(p),int(((p[-1]-65)//3)%2==0))
            a=A.apply(r.state,p);z=[0,0]
            for w in suf:
                assert len(w)==18 and A.apply(a,w)==A.ID
                key=A.types(p+w)
                for i in (0,1):z[i]+=A.numerator(26+i,key)
            for i in (0,1):total[i]+=inv*F(z[i],B*18**(26+i))
            counter['prefixes']+=1;counter['suffixes']+=len(suf)
    return tuple(1-x for x in total)
def trigger(r,i,d):return r.root[i]<1 and r.side()*d>0
def needs(r,z):return any(trigger(r,i,d) for i,d in enumerate(z))
def share(r,i,values):
    w=values[0];v=max(F(0),w)
    if not trigger(r,i,w):return v
    assert len(values)==REPEATS
    pos=sum(z for z in values if z>0)
    neg=sum(-z for z in values if z<0)
    count=sum(int(z*r.side()>0) for z in values)
    assert count>0
    return v-F(min(pos,neg),count)
def adjust(group,j,i):
    h=[x.h[i] for x in group]
    caps=[clip(math.floor(U*x.root[i]))+4000 for x in group]
    # Find the shift a such that sum min(a-h_i,cap_i)=0.
    order=sorted(range(M),key=lambda u:caps[u]+h[u])
    a=F(sum(h),M)
    for k,m in enumerate(order):
        if a<=caps[m]+h[m]:break
        a=F(a*(M-k)-caps[m]-h[m],M-k-1)
    v=[min(a-b,c) for b,c in zip(h,caps)]
    assert sum(v)==0
    return F(v[j],U)
def center(group,other,i):
    total=sum(cheap(r.f,i) for r in group)
    return F(sum(max(-10000*M,min(10000*M,sum(cheap(f,i) for f in b)-total)) for b in other),U*CHEAP*M)
def lines(name):
    with open(name,'rb') as f:
        for row in f:
            assert row.endswith(b'\n')
            yield row[:-1]
def paired(name,counter,partial=False):
    labels=lines(name+'.labels');inputs=lines(name+'.in');outputs=lines(name+'.out')
    for first in outputs:
        second=next(outputs)
        rec=[Root(row,next(inputs)) for row in (first,second)]
        b,w=next(labels).split()
        assert b in (b'0',b'1') and len(w)==26
        x,y=rec[::(-1 if b==b'1' else 1)]
        assert A.apply(x.state,w)==A.apply(x.state,A.reduce(w))==A.ID
        counter['short_words']+=first.count(b',')+second.count(b',')
        yield x,y,w
    if not partial:assert next(inputs,None)==next(labels,None)==None
def chunks(it):
    while True:
        a=list(itertools.islice(it,M))
        if not a:break
        assert len(a)==M
        yield a
def base_samples(name,counter):
    labels=lines(name+'.labels');outputs=lines(name+'.out')
    for lab in labels:
        a,b=next(outputs),next(outputs)
        y=b if lab[0]==48 else a
        yield Root(y,y.split(b',')[0])
    assert next(outputs,None)==None
def loaded(name,samples,counter,partial=False):
    choices=lines(name+'.choice');ext=lines(name+'.ext');output=lines(name+'.values')
    for group in chunks(samples):
        row=next(output,None)
        if row is None:assert partial;return
        j=int(next(choices));assert 0<=j<M
        r=group[j]
        z=read_packet(r,next(ext),row,counter)
        yield group,j,r,z
    if not partial:assert next(choices,None)==next(ext,None)==next(output,None)==None
def aux(name):return str(Path('results/focus')/Path(name).name)
def follow(name,rows,counter,partial=False):
    t=aux(name)
    ext=lines(t+'.ext');output=lines(t+'.values');uniforms=lines(t+'.cheap')
    for group,j,r,z in rows:
        other=[[tables()(A.sticker_state(next(uniforms))) for _ in range(M)] for _ in range(CHEAP)]
        l=[z]
        if needs(r,z):
            for _ in range(REPEATS-1):
                out=next(output,None)
                if out is None:assert partial;return
                l.append(read_packet(r,next(ext),out,counter))
            counter['repeat_groups']+=1
        a=[]
        for i,d in enumerate(zip(*l)):
            h=share(r,i,d)+adjust(group,j,i)+center(group,other,i)
            assert h<=F(114,100)
            a.append(h)
        yield a
    if not partial:assert next(ext,None)==next(output,None)==next(uniforms,None)==None

def run(names,lower=False,partial=False):
    assert len(set(names))==len(names)
    lo=[];hi=[];counter=collections.Counter()
    for name in names:
        l,u=len(lo),len(hi)
        y=[]
        for a,b,w in paired(name,counter,partial):
            lo.append(tuple(lows(a,b,w)))
            if not lower:y.append(b)
        if not lower:hi.extend(follow(name,loaded(name,iter(y),counter,partial),counter,partial))
        print(name,'pairs',len(lo)-l,'groups',len(hi)-u,flush=True)
    print(dict(counter))
    return lo,hi
def exact(data,t,upper):
    stakes=UP if upper else DOWN
    s=-1 if upper else 1
    x=[math.floor(s*y*A.UNIT) for y in data]
    shift=-s*t*A.UNIT;assert shift.denominator==1
    shift=int(shift)
    d=A.UNIT*1000;total=0
    for r in stakes:
        a=A.VER
        for u in x:
            f=d+r*(u+shift)
            assert f>0
            a=a*f//d
        total+=a
    return F(total,len(stakes)*A.VER)
def summary(rows,up,queries):
    if not rows:return
    for i,z in enumerate(zip(*rows)):
        label=('upper' if up else 'lower')+str(26+i)
        print(label,'mean %.10f'%(float(sum(z)/len(z))),'sd %.8f'%statistics.pstdev(map(float,z)))
        for t in [F(1,4)]+queries[label]:
            assert F(18,100)<=t<=F(32,100)
            e=exact(z,t,up)
            print(label,'t=%.7f'%float(t),'log E ~',A.strength(e),'floor(E)=',math.floor(e),'reject',e>=10**13,flush=True)
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('names',nargs='+')
    p.add_argument('--at',action='append',default=[])
    p.add_argument('--lower-only',action='store_true')
    p.add_argument('--partial',action='store_true')
    a=p.parse_args();q=collections.defaultdict(list)
    for s in a.at:
        key,value=s.split('=');assert key in ('lower26','lower27','upper26','upper27')
        q[key].append(F(value))
    lo,hi=run(a.names,a.lower_only,a.partial)
    summary(lo,False,q);summary(hi,True,q)
if __name__=='__main__':main()
