"""Independent, standard-library checks for all 90 displayed ordinates.

From the package root, run python3 scripts/check_numerical_curve.py.
Use decay/replay_numerical.py to go one level deeper and recompute the
moments from the sampled data in the numerical supplement.
"""
import csv, math, statistics
from fractions import Fraction as Q
from pathlib import Path

D=Path("decay")
SIDES=("lower","upper")
N={"roots17":98304,"roots18":16384,"main":2048,"extended":208,
   "original":656,"control":8192,"miss_short":98304,"miss_long":262144}
SCORES={(26,"lower"):("primary26",49152),(26,"upper"):("upper26",4096),
        (27,"lower"):("lower27",32768),(27,"upper"):("upper27",4096)}
COUNTS=(1,18,243,3240,43239,574908,7618438,100803036,1332343288,
        17596479795,232248063316,3063288809012,40374425656248,
        531653418284628,6989320578825358,91365146187124313)
SIZE=math.factorial(8)*math.factorial(12)*3**7*2**10
def rows(f):
    with open(f,newline="") as g:return list(csv.DictReader(g))
def equal(x,y,atol=1.e-11):
    assert abs(float(x)-float(y))<=atol,(x,y)
def critical(p,d):
    # Large-df Student quantile through the fourth inverse power.
    assert d>100
    z=statistics.NormalDist().inv_cdf(p)
    return (z+(z**3+z)/(4*d)+(5*z**5+16*z**3+3*z)/(96*d**2)
           +(3*z**7+19*z**5+17*z**3-15*z)/(384*d**3)
           +(79*z**9+776*z**7+1482*z**5-1920*z**3-945*z)/(92160*d**4))
def limits(avg,cap,k):
    if not cap:
        assert not avg
        return (0.,0.)
    r=avg/cap
    def end(a):
        b=r
        for _ in range(63):
            m=(a+b)/2
            if m==b or m==a:break
            s=0.
            if r:s+=r*math.log(r/m)
            if r!=1:s+=(1-r)*math.log((1-r)/(1-m))
            if k*s>math.log(600):a=m
            else:b=m
        return cap*b
    return end(0.),end(1.)
def inputs():
    data={}
    for rec in rows(D/"numerical-moments.csv"):
        f,n,side,key=float(rec["fraction"]),int(rec["n"]),rec["side"],rec["group"]
        assert f in (1,.5,.75) and n in range(16,46) and side in SIDES
        j=(f,n,side,key)
        assert j not in data
        k=int(rec["count"])
        assert k==int(N[key]*f)
        s,t,a,b,cap=(float(rec[q]) for q in ("sum","sum2","plus","minus","cap"))
        assert min(t,a,b,cap)>=0
        equal(s,a-b,1.e-10*max(1.,a,b))
        v=(t-s*s/k)/((k-1)*k)
        assert v>=-3.e-18
        data[j]=(s/k,max(0.,v),a/k,b/k,cap,k)
    assert len(data)==3*30*2*len(N)
    return data
def estimate(data,f,n,side):
    main=[];offset=[];variances=[];allvar=[];lo=[];hi=[]
    for key in N:
        y,var,a,b,cap,k=data[f,n,side,key]
        allvar.append(var)
        if not key.startswith('miss_'):
            assert not cap
            main.append(y)
            variances.append((var,k))
        else:
            offset.append(y)
            if f<1:continue
            if key=='miss_long':
                x,z=limits(a,cap,k)
                lo.append(x);hi.append(z)
            else:assert not a
            if side=='lower':
                x,z=limits(b,cap,k)
                lo.append(-z);hi.append(-x)
            else:assert not b
    raw=math.fsum(main)
    mu=raw+math.fsum(offset)
    v=math.fsum(a for a,k in variances)
    df=v*v/math.fsum(a*a/(k-1) for a,k in variances)
    d=critical(.98,df)*math.sqrt(v)
    return mu,math.sqrt(math.fsum(allvar)),raw-d+math.fsum(lo),raw+d+math.fsum(hi)
def archive():
    a={}
    for j,(key,size) in SCORES.items():
        v=[int(x) for x in (Path("results/scores")/(key+".txt")).read_text().splitlines()]
        assert len(v)==size
        a[j]=float(Q(sum(v),size*10**14))
    return a
def check_record(row,side,v):
    for key,a in zip((side,side+"_mc_se",side+"_ci_low",side+"_ci_high"),v):
        equal(row[key],a,3.e-11 if "_ci_" in key else 1.e-12)
def verify(table=None):
    if not __debug__:raise ValueError("Run without -O")
    if table is None:table=rows("TV-decay.csv")
    data=inputs()
    exact=archive()
    comp=rows(D/"comparison-26-27.csv")
    assert len(comp)==4
    checks={(int(q["n"]),q["side"]):q for q in comp}
    stability=rows(D/"stability.csv")
    assert len(table)==len(stability)==45
    assert checks.keys()==SCORES.keys()
    shifts=[]
    for n,(a,r) in enumerate(zip(table,stability,strict=True),1):
        assert n==int(a['n'])==int(r['n'])
        for side in SIDES:
            if n<=15:
                cardinality=18 if n==1 else sum(COUNTS[:n+1])
                mu=1-Q(cardinality,SIZE)
                assert 18**n<SIZE and abs(Q(a[side])-mu)<=Q(1,10**26)
                check_record(a,side,(mu,0,mu,mu))
                assert a[side+'_method']=='exact'
                for f in (50,75):assert float(r[f'{side}_{f}_minus_100_px'])==0
                continue
            baseline=estimate(data,1.,n,side)
            check_record(a,side,baseline)
            assert a[side+'_method']==('event' if side=='lower' else 'shortfall')
            if (n,side) in SCORES:
                t=exact[n,side]
                q=checks[n,side]
                equal(q['original_paper'],t)
                equal(q['new_curve_method'],baseline[0])
                equal(q['new_method_se'],baseline[1])
                equal(q['difference_px'],630*(baseline[0]-t),1.e-8)
            for f in (.5,.75):
                y=estimate(data,f,n,side)[0]
                px=(y-float(a[side]))*630
                equal(r[f'{side}_{int(100*f)}_minus_100_px'],px,1.e-8)
                if f==.75:shifts.append((abs(px),n,side))
        assert 0<=float(a['lower'])<=float(a['upper'])+1.e-13<=1+1.e-13
    print("Largest displacement from the four archived estimates in full-plot pixels",
          max(abs(float(q['difference_px'])) for q in comp))
    print("Verified exact values through move 15 and numerical moments at all 30 later times.")
    print("All 90 plotted coordinates, pointwise intervals and sample-size comparisons agree.")
    print("Largest 75% to 100% change in pixels, move and side:",max(shifts))
if __name__=="__main__":verify()
