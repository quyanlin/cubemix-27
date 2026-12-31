"""Analyze root pairs and uniform groups in generation order, with no bootstrapping."""
from design import *
from math import log,exp
import numpy as np

def root_rows(name):
    with open(name+'.labels') as labels, open(name+'.in') as ins,open(name+'.out') as sol:
        for row in labels:
            x,y=ins.readline().strip(),ins.readline().strip()
            a,b=sol.readline().strip(),sol.readline().strip()
            if not b:break
            assert a.split(',')[0]==x and b.split(',')[0]==y
            flip,w=row.split()
            if flip=='1':a,b=b,a
            yield a,b,w
def lows(name):
    for a,b,w in root_rows(name):
        e=F(edge_stat(b[:20]),100)
        l,k=nums(reduce_word(w))
        ret=[classifier(a),classifier(b),simple(a),simple(b)]
        for j in range(2):
            ret.append(ret[2*j]-ret[2*j+1]-F(predictor(l,k,j),100)+predict_mean(j)+e)
        yield ret

def group(row,extrow,seq):
    x,v=split(row)
    z=extrow.strip().split(':')
    assert z[0]==x and seq[0]==x and [w.split(',')[0] for w in z[1:]]==seq[1:]
    bs=budget(row)
    assert sum(bs)==len(seq)-1
    assert len(set(seq[1:bs[0]+1]))==bs[0]
    acc=[sum((value(n,w) for w in v),F(0)) for n in (27,28)]
    i=0
    for j,b in enumerate(bs,1):
        for _ in range(b):
            i+=1
            p,*suffixes=z[i].split(',')
            assert len(p)==j
            den=b*(F(1,18) if j==1 else qgiven(p,18))
            if suffixes:
                counts=[nums(p+w)[1] for w in suffixes]
                for h,n in enumerate((27,28)):
                    acc[h]+=sum((weight(n,18+j,c) for c in counts),F(0))/den
    return [max(F(0),1-d) for d in acc]

def highs(name):
    U=iter(urows(name))
    with open(name+'.choice') as choices,open(name+'.ext') as ins,open(name+'.values') as sol:
        for row in sol:
            block=[next(U) for _ in range(M)]
            h=list(map(control,block))
            i=int(choices.readline());assert 0<=i<M
            off=sum(h)/M-h[i]
            z=group(block[i],row,ins.readline().split())
            yield z+[v+off for v in z]

def evidence(y,t,upper):
    rates=np.array(LAMBDA_HIGH if upper else LAMBDA_LOW,float)
    z=t-y if upper else y-t
    loge=np.array([np.log1p(r*z).sum() for r in rates])
    return loge.max()+np.log(np.exp(loge-loge.max()).mean())

def invert(y,upper,alpha=1e-13):
    a,b=.220,.280
    for _ in range(36):
        x=(a+b)*.5
        if (evidence(y,x,upper)>=-log(alpha))==upper:b=x
        else:a=x
    return b if upper else a
def report(rows,upper=False):
    if not len(rows):return
    A=np.array(rows,dtype=float)
    print('observations',len(A),'means',np.round(A.mean(axis=0),8),'std',np.round(A.std(axis=0),6))
    if not upper:print('raw differences',A[:,0].mean()-A[:,1].mean(),A[:,2].mean()-A[:,3].mean())
    for kind,v in zip(('upper27','upper28') if upper else ('primary26','simple26'),A[:,-2:].T):
        print(kind,'log E',round(evidence(v,.25,upper),5),'confidence limits',[round(invert(v,upper,x),7) for x in [1e-2,1e-5,1e-9,1e-13]])
if __name__=='__main__':
    high=sys.argv[1]=='upper'
    fun=highs if high else lows
    report([v for name in sys.argv[2:] for v in fun(name)],high)
