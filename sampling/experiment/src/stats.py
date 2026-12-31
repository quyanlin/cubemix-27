from words import counts,size,G
import numpy as np
import sys
def wt(n):
    p=counts(n)
    return np.array([[G*p[l-2*b,b]/18**n for b in range(20)] for l in range(36)])
def nums(w):
    x=[(ord(c)-65)//6 for c in w]
    return len(w),sum(a==b for a,b in zip(x,x[1:]))
def readpilot(path):
    rows=[line.strip().split(',') for line in open(path)]
    step=np.array([int(x[1]) for x in rows])
    raw=[x[2] for x in rows]
    words=[[nums(w) for w in x[4:]] for x in rows]
    dist=np.array([v[0][0] if v else 18 for v in words])
    return step,raw,words,dist
def pilot(path):
    step,x,w,d=readpilot(path)
    print('N',len(step))
    for n in [0,26,27,28]:
        if not np.any(step==n):continue
        print('step',n,'dist',np.bincount(d[step==n]),'tv17',np.mean(d[step==n]<=17)-np.mean(d[step==0]<=17))
        if n:
            t=wt(n)
            s=np.array([sum(t[l,b] for l,b in v) for v in w])
            for v1 in [.01,.03,.05,.08,.11,.15,.20,.25,.30,.4,.5,.75,1]:
                z=s>=v1
                print(v1,*(round(a,4) for a in (z[step==n].mean(),z[step==0].mean(),z[step==n].mean()-z[step==0].mean())))
if __name__=='__main__':pilot(sys.argv[1])
