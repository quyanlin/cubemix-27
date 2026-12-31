"""Independent arithmetic for the two Monte Carlo streams.

This script imports no code from the manuscript. Its inputs are the ordered
unrounded rational observations reconstructed from the solutions. It bounds
the products from both sides and tests each endpoint and adjacent grid point.
"""
from __future__ import annotations
import argparse
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from pathlib import Path
import json

STAKE_H = (4,8,12,16,20,24,28,32,40,50,60,75,100)
STAKE_V = (40,80,120,160,200,250,300,350,400,460,520,580,640,700,760,820,880,940,1000)
GRID = 10**6
UNIT = 10**60

def require(test,where):
    if not test:
        raise ValueError(where)

def fmt(q,root=False):
    with localcontext() as ctx:
        ctx.prec=55
        v=D(q.numerator)/D(q.denominator)
        return f"{v.sqrt() if root else v:.15f}"

def read(folder,upper):
    name="upper27" if upper else "primary26"
    batches=[("b",4096),("c",512),("u01",64)] if upper else [
        ("a",16384),("b",32768),("c",4096),("d",51200)]
    xs=[]
    for tag,n in batches:
        raw=folder/"observations"/tag/(name+".rational")
        data=list(map(F,raw.read_text().splitlines()))
        require(len(data)==n,"batch size")
        xs.extend(data)
    # Also check that the supplied integer stream was rounded outwards.
    rounded=list(map(int,(folder/"precision"/(name+".txt")).read_text().splitlines()))
    require(len(rounded)==len(xs),"integer stream length")
    for x,y in zip(xs,rounded):
        if upper:
            require(x<=F(114,100) and y-1<x*10**14<=y,"V ceiling and rounding")
        else:
            require(x>=-F(224,100) and y<=x*10**14<y+1,"H floor and rounding")
    return name,xs

def moments(folder,name,xs,upper):
    saved=json.loads((folder/"precision"/"moments.json").read_text())[name]
    points=[4096,4608,4672] if upper else [49152,104448]
    require([q["n"] for q in saved]==points,"checkpoints")
    out=[]
    for q,n in zip(saved,points):
        # Shift first, then sum squares of deviations from the true sample mean.
        part=xs[:n]
        mean=sum(part,F(0))/n
        dev=sum(((x-mean)**2 for x in part),F(0))
        se2=dev/(n*(n-1))
        require(mean*n==F(q["sum"]) and dev+n*mean**2==F(q["sum_of_squares"]),"moments")
        require(fmt(mean)==q["mean"] and se2==F(q["SE_squared"]) and fmt(se2,True)==q["SE"],
                "published standard error")
        good=se2<=F(18,10000)**2
        require(good==q["target_met"]==(n==len(xs)),"precision rule")
        row={"n":n,"mean":fmt(mean),"se":fmt(se2,True),"target":good}
        print(name,n,"mean",row["mean"],"SE",row["se"],"target",good,flush=True)
        out.append(row)
    return out

def envelope(xs,tick,upper):
    stakes=STAKE_V if upper else STAKE_H
    sign=-1 if upper else 1
    lo=[UNIT]*len(stakes)
    hi=lo.copy()
    unit=UNIT*len(stakes)
    top=roof=unit
    where=0
    for i,x in enumerate(xs,1):
        # Exact factor 1+lambda*Delta(x,t), applied with directed integer division.
        d=x.denominator*GRID*1000
        z=sign*(x.numerator*GRID-x.denominator*tick)
        factors=[d+j*z for j in stakes]
        require(min(factors)>0,"positive factors")
        lo=[v*w//d for v,w in zip(lo,factors)]
        hi=[-(-v*w//d) for v,w in zip(hi,factors)]
        a,b=sum(lo),sum(hi)
        if a>top:
            top,where=a,i
        roof=max(roof,b)
    require(roof>=top and b>=a,"enclosure order")
    # The two enclosing integers must have the very same integer part.
    require(roof//unit==top//unit and b//unit==a//unit, "interval too wide")
    return {"peak_floor":top//unit,"last_floor":a//unit,"peak_index":where}

def confirm(folder,upper):
    name,xs=read(folder,upper)
    info={"moments":moments(folder,name,xs,upper)}
    joint=json.loads((folder/"precision"/"joint.json").read_text())
    endpoints=[("peak",249473 if upper else 259082),
               ("last",249534 if upper else 258769)]
    cutoff=2*10**13
    quarter=envelope(xs,250000,upper)
    print(name,"at one quarter",quarter,flush=True)
    require(quarter["peak_floor"]>=quarter["last_floor"]>=cutoff,"quarter")
    require(quarter["peak_index"]==joint["at_one_quarter"][name]["at"],"peak location")
    if upper:
        require(quarter["peak_floor"]<2*10**14,"next level")
    info["quarter"]=quarter
    # Re-start at the predesignated extension boundary. These data are also
    # in the pooled sample, so this is a sensitivity check only.
    fresh=xs[(4096 if upper else 49152):]
    new=envelope(fresh,250000,upper)
    require(len(fresh)==(576 if upper else 55296) and new["peak_floor"]>=1000,
            "replication check")
    info["extension_only"]={"n":len(fresh),**new}
    print(name,"extension only",len(fresh),new,flush=True)
    for which,tick in endpoints:
        side=-1 if upper else 1
        ok=envelope(xs,tick,upper)
        no=envelope(xs,tick+side,upper)
        a=ok[which+"_floor"]
        b=no[which+"_floor"]
        require(a>=cutoff>b,"one-sided inversion")
        require(tick==joint[which][name]["tick"],"reported endpoint")
        print(name,which,"ticks",tick,tick+side,"integer parts",a,b,flush=True)
        info[which]={"pass_tick":tick,"fail_tick":tick+side,"pass":ok,"fail":no}
    return name,info

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("experiment",type=Path)
    p.add_argument("--report",type=Path)
    a=p.parse_args()
    data=dict(confirm(a.experiment,upper) for upper in (False,True))
    if a.report:
        a.report.write_text(json.dumps(data,indent=2)+"\n")
    print("The ordered raw rational streams reproduce the means, SEs, checkpoints and endpoints.")

if __name__=="__main__":
    main()
