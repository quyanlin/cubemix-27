from proposal import *
import itertools
def readupper(path,n0=27,k=18,ns=range(25,31),limit=None):
    rho=length_probs(n0,k)
    W=np.array([wt(n) for n in ns])
    X=[];S=[];A=[];length=[];Y=[];N=[];B=None
    for row in itertools.islice(open(path),limit):
        line=row.strip().split(':')
        x,*q=line[0].split(',')
        X.append(x)
        s=np.zeros(len(ns));a=s.copy()
        for w in q:
            l,b=nums(w)
            if l<k:s+=W[:,l,b]
            else:a+=W[:,l,b]
        S.append(s);A.append(a)
        if len(line)==1:
            length.append(None);Y.append(None);N.append(0);continue
        if B==None:B=len(line)-1
        assert len(line)-1==B
        L=[];y=[];cnt=0
        for sub in line[1:]:
            p,*v=sub.split(',')
            l=len(p)+k;L.append(l)
            t=float(qgiven(p,k)*Fraction(rho[l],sum(rho.values())))
            g=np.zeros(len(ns));cnt+=len(v)
            for w in v:
                u,b=nums(p+w); assert u==l
                g+=W[:,u,b]
            y.append(g/t)
        Y.append(np.array(y));length.append(L);N.append(cnt)
    S=np.array(S);A=np.array(A)
    for i,v in enumerate(Y):
        if v is None:
            Y[i]=np.zeros((B,len(ns)));length[i]=[0]*B
    return np.array(X),S,A,np.array(Y),np.array(length),np.array(N)
def describe(X,S,A,Y,L,N,ns=range(25,31)):
    print(len(X), 'states',Y.shape[1],'prefixes; mean solutions per prefix',N.mean()/Y.shape[1])
    print('short TV, 1-prefix, 2, 3, 6, 9, 18, se; spread of long estimates, quantiles D')
    for j,n in enumerate(ns):
        D=(S+A)[:,j]
        W=Y[:,:,j]
        group=[]
        for b in [1,2,3,6,9,18,24,36,48,60,72,90,120,144,192,240]:
            if b>W.shape[1]:continue
            z=W[:,:W.shape[1]//b*b].reshape(len(X),-1,b).mean(axis=-1)
            group.append(max(0,(1-D[:,None]-z).clip(0).mean()))
        obs=(1-D-W.mean(axis=1)).clip(0)
        q=np.quantile(D+W.mean(axis=1),[0.1,.25,.5,.75,.9,.95])
        print(n,np.round(group,4),'%.4f'%obs.mean(),'se %.4f'%(obs.std()/np.sqrt(len(X))),'V %.4f'%W[D<1].var(axis=1).mean(),np.round(q,3))
if __name__=='__main__':
    x=readupper(sys.argv[1])
    describe(*x)
