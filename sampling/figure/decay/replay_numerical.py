"""Recompute the chart from the retained samples. Requires Python 3.10+ and NumPy.

From the package root run python3 decay/replay_numerical.py. The code
starts from short-solution counts, fixed regression inputs, weighted
prefix totals, omission records and block means of direct simulations.
No solver, rates of convergence or fitted sequence of ordinates are used.
"""
import csv,sys,math,json
from pathlib import Path
from collections import Counter
import numpy as np
HERE=Path(__file__).resolve().parent
D=HERE/'numerical'
sys.path[:0]=[str(HERE.parent/'src'),str(HERE.parent/'scripts')]
from words import size, G, advance
import check_numerical_curve as verify

def archive(name):
    with np.load(D/(name+'.npz'),allow_pickle=False) as h:
        return dict(h)
def weights():
    w=np.zeros((53,53,27))
    v=np.zeros_like(w)
    coeff=Counter({(0,0):1})
    for t in range(53):
        total=0
        for (a,b),c in coeff.items():
            total+=c*size(a,b)
            w[t,a+2*b,b]=c*G/18**t
            v[t,a+2*b,b]=c*size(a,b)/18**t
        assert total==18**t
        coeff=advance(coeff)
    return w,v

W,M=weights()
P=M[16:46,19:46].sum(axis=2)
p=P.sum(axis=1)
scales=np.loadtxt(D/'scale.txt')
coefficients={k:np.loadtxt(D/f'guide{k}.txt') for k in (17,18)}
control=np.loadtxt(D/'controls.txt')[:30]
assert P.shape==(30,27)
def logistic(a):
    return 1/(1+np.exp(-a))
def trim(u):
    return np.clip(u,-4,4)
def predict(f,h,depth):
    # Short contributions at time 26 are fixed inputs to the guide at every n.
    z=f/scales
    a=trim(z[:,4])
    c=trim(z[:,:3].sum(1)/math.sqrt(3))
    d=trim(z[:,[3,5,6,7]].sum(1)/2)
    u=trim(z[:,8:].sum(1)/math.sqrt(7))
    freq=h.sum(axis=2)
    def density(ell):
        return h[:,ell]@W[26,ell,:10]/M[26,ell].sum()
    features=[np.ones(len(h)),*z.T,*map(trim,(a*a-1,c*c-1,a*c,c*d,a*u,c*u)),
              np.minimum(3,freq[:,17]),np.minimum(1,freq[:,17]),np.log1p(np.minimum(10,density(17))),
              (freq[:,:17].sum(1)>0)]
    if depth==18:
        f1=np.sqrt(np.minimum(30,freq[:,18]).astype(float))-2
        f2=np.log1p(np.minimum(15,density(18)))-.5
        features.extend([f1,f2,f1*c,f1*a,f1*d,f2*c,f2*a,np.clip((freq[:,18].astype(float)-5)/4,-1.25,4)])
    forecast=np.exp(np.clip(np.column_stack(features)@coefficients[depth][:45-depth].T,-4,2))
    s=np.einsum('ilb,tlb->it',h[:,:depth+1],W[16:46,:depth+1,:10],optimize=True)
    remainder=forecast[:,18-depth:]*1.
    guide=s+remainder@P.T
    if depth==17:guide+=forecast[:,:1]*M[16:46,18].sum(1)
    b=logistic(control[:,0]+f@control[:,1:].T)
    return s,guide,b,remainder
def stage(f,h,k):
    s,g,b,m=predict(f,h,k)
    return np.maximum(0.,1-g)+b*((m-1.)@P.T)
def base_groups():
    groups={}
    seen=set()
    for n in (17,18):
        raw=archive('s'+str(n))
        a=[]
        assert not (set(raw['x'])&seen)
        seen.update(raw['x'])
        for i in range(0,len(raw['f']),1024):
            idx=slice(i,i+1024)
            f,h=raw['f'][idx],raw['h'][idx]
            y=stage(f,h,n)
            if n==18:y-=stage(f,h,17)
            a.append(y)
        groups['roots'+str(n)]=np.concatenate(a)
    b=archive('walks')['blocks']
    assert b.shape[1:]==(27,3) and np.all((b>=0)&(b<=1)) and np.all(b[:,:,1]<=b[:,:,2])
    assert np.all(b[:,:,2]*2048==np.floor(b[:,:,2]*2048))
    val=np.zeros((len(b),30))
    val[:,3:]=b[:,:,0]*p[3:]-b[:,:,1]
    groups['control']=val
    return groups,seen

def recover():
    r=archive('omitted')
    _,guide,b,_=predict(r['f'],r['h'],18)
    phi=(guide<1).astype(float)
    groups={}
    k=int(r['k'])
    for key,ix,number,horizon,subset,coeff in (
          ('miss_short',slice(0,k),int(r['ns']),slice(16,40),slice(None),0),
          ('miss_long',slice(k,None),int(r['nl']),slice(19,53),slice(19,None),1)):
        i,l,d=r['a'][ix].T
        assert np.all(np.diff(i)>0) and min(i)>=1 and max(i)<=number
        assert np.all((l>18)==bool(coeff))
        hull=M[horizon].max(axis=0)
        norm=math.fsum(hull[subset].ravel())
        a=M[16:46,l,d].T*(norm/hull[l,d,None])
        z=a*(coeff*b[ix])
        groups[key]=(i,number,z-a*phi[ix],z)
    return groups

def prefix_groups(seen,rounds=None):
    # Weight each stratum by its total number of independent prefix slots.
    old,boost,e=map(archive,['main','boost','extension'])
    n=len(e['x']);nb=len(boost['x']);ns=len(old['x'])
    assert np.array_equal(boost['x'][:n],e['x'])
    for q in old,boost:
        assert not (seen&set(q['x']))
        seen.update(q['x'])
    assert len(seen)==98304+16384+ns+nb
    a=e['old'];c=e['new']
    assert a.sum()==49160 and np.all(a[21:]==0) and np.all(c[:9]==0)
    params=json.loads((D/'plan.json').read_text())
    batches=e['packets']
    assert batches.shape[1:]==(n,27,27) and 1<=len(batches)<=8
    assert np.array_equal(c,len(batches)*np.array(params['additional_prefixes']))
    assert np.allclose(batches.sum(axis=0),e['raw'],atol=0.,rtol=2.e-14)
    if rounds is not None:
        assert 1<=rounds<=len(batches)
        c=rounds*np.array(params['additional_prefixes'])
        e['raw']=batches[:rounds].sum(axis=0)
    big=8*a
    full_budget=a*ns+big*nb+c*n
    assert np.all(full_budget>0)
    records={}
    def piece(z):
        v=np.zeros((len(z),27,27));v[:,:21,:21]=z
        return v
    def density(z,weights):
        return np.einsum('ilb,tlb,l->it',z,W[16:46,19:46],weights,optimize=True)
    def gap(delta,phi):
        return np.where(phi,np.maximum(-delta,0.),np.maximum(delta,0.))
    for name,group,idx,mass in [('main',old,slice(None),a),
                                ('extended',boost,slice(0,n),big+c),
                                ('original',boost,slice(n,None),big)]:
        f,h,z=[group[key][idx] for key in ('f','h','z')]
        r,g,b,forecast=predict(f,h,18)
        phi=g<1.
        base=piece(z)
        if name=='extended':
            v=(base*big[None,:,None]+e['raw'])/mass[None,:,None]
        else:v=base
        k=len(f)*mass/full_budget
        y=(phi.astype(float)-b)*((forecast*k)@P.T-density(v,k))
        difference=np.zeros_like(y)
        if name!='main':
            dhat=1-r-density(base,big/(big+c))-(forecast*(c/(big+c)))@P.T
            aux=gap(dhat,phi)*(nb-n)/nb
            if name=='extended':
                d=1-r-density(v,np.ones(27))
                hinge=gap(d,phi)
                assert np.all(hinge>=0)
                assert np.max(abs(hinge+phi*d-np.maximum(0.,d)))<1.e-13
                difference=hinge-aux
            else:difference=aux
        records[name]=(y,y+difference)
    return records

def prefix_comparison(seen,linear,preview):
    batches=len(archive('extension')['packets'])
    if not preview:assert batches==8
    def contribution(g):
        return sum(np.stack([u.mean(axis=0) for u in row],axis=1) for row in g.values())
    full=contribution(linear)
    base=np.array([[float(r[s]) for s in verify.SIDES] for r in verify.rows(HERE.parent/'TV-decay.csv')])
    records=verify.rows(HERE/'prefix-stability.csv')
    assert len(records)==45*batches
    for j in range(1,batches+1):
        a=base.copy()
        change=contribution(prefix_groups(seen.copy(),j))-full
        assert np.max(abs(change[:12]))<1.e-12
        a[27:]+=change[12:]
        for i,r in enumerate(records[45*(j-1):45*j]):
            assert int(r['n'])==i+1 and int(r['batches'])==j
            for k,s in enumerate(verify.SIDES):
                verify.equal(r[s],a[i,k])
                verify.equal(r[s+'_minus_full_px'],630*(a[i,k]-base[i,k]),1.e-8)
            verify.equal(r['width'],a[i,1]-a[i,0])
    print('Verified the effect of additional prefix draws at all 45 moves for',batches,'budgets.')

def check(preview=False):
    groups,seen=base_groups()
    linear=prefix_groups(seen.copy())
    prefix_comparison(seen,linear,preview)
    sparse=recover()
    data={}
    for row in verify.rows(HERE/'numerical-moments.csv'):
        key=(float(row['fraction']),int(row['n']),row['group'],row['side'])
        assert key not in data
        data[key]=row
    assert len(data)==3*30*8*2
    maximum=0.
    for name in list(groups)+list(linear)+list(sparse):
        for fraction in (1.,.5,.75):
            for s,side in enumerate(('lower','upper')):
                if name in sparse:
                    i,N,*arr=sparse[name]
                    size=int(fraction*N)
                    block=arr[s][i<=size]
                else:
                    a=groups[name] if name in groups else linear[name][s]
                    size=int(len(a)*fraction)
                    block=a[:size]
                sums=(block.sum(0),(block**2).sum(0),
                        np.maximum(0.,block).sum(0),np.maximum(0.,-block).sum(0))
                for n in range(16,46):
                    ref=data.pop((fraction,n,name,side))
                    assert int(ref['count'])==size
                    for field,vals in zip(('sum','sum2','plus','minus'),sums):
                        v=float(ref[field])
                        error=abs(vals[n-16]-v)/max(1.,abs(v))
                        assert error<1.e-9,(name,fraction,n,side,field,v,vals[n-16],error)
                        maximum=max(maximum,error)
        print('Verified sample group',name)
    assert not data
    print('Checked 1,440 sets of moments. Maximum scaled discrepancy',maximum)
    if not preview:verify.verify()
if __name__=='__main__':
    if not __debug__:raise ValueError('Use Python with assertions enabled')
    check()
