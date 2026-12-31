"""Compare two complete sets of records, independent of spectral/verify.py.

Keep the operation identifiers, sizes, parameters and exact integers.
Only the two display decimals on step/norm rows are removed. The result
is a per-file fingerprint, a file count and a coordinate update count.
"""
import argparse
from pathlib import Path
from decimal import Decimal
from hashlib import sha256
import json
from math import comb

NAMES = (["gap/long.dat","gap/gram.log"] +
         [f"gap/i{j}.log" for j in range(7)] + [f"gap/b{j}.log" for j in range(7,13)]
         + ["final/t7.log","final/t8.log","gap/m2.log","gap/m4.log","gap/g.log"])

def require(test,ctx):
    if not test:
        raise ValueError(ctx)

def digest(data):
    return sha256(data).hexdigest()

def parse(path):
    content=path.read_bytes()
    lines=[]
    for no,line in enumerate(content.decode("ascii").splitlines()):
        row=line.split()
        require(row,(path,no))
        if row[0] in {"cheb","power","norm"}:
            prefix=2 if row[0]=="norm" else 3
            require(len(row)==prefix+2,(path,no,"display column count"))
            for field in row[prefix:]:
                v=Decimal(field)
                require(v.is_finite() and v>=0,(path,no,"display"))
            row=row[:prefix]
            require(row[-1].isdecimal() and int(row[-1])<2**128,(path,no,"norm"))
        lines.append(row)
    return lines,digest(content)

def steps(rows,m,f,period):
    curve=[["cheb",str(i)] for i in [*range(0,m,10),m]]
    curve+=[["power",str(i)] for i in [*range(period,f,period),f]]
    require([r[:2] for r in rows]==curve,"step numbers and order")

def properties(name,rows):
    if name=="gap/long.dat":
        require(len(rows)==501,"moments")
        for i,r in enumerate(rows):
            require(int(r[0])==i and len(r)==i//16+2,"return index")
            require(all(v.isdecimal() and int(v)<2**64 for v in r[1:]),"return limb")
            require(0<sum(int(v)<<(64*j) for j,v in enumerate(r[1:]))<=16**i,"return")
        return 0
    if name=="gap/gram.log":
        require([r[0] for r in rows]==["direct","parseval"],"Gram rows")
        require(all(len(r)==8 and all(v.isdecimal() and int(v)<2**128 for v in r[1:]) for r in rows),"Gram")
        a,b=[sum(int(v)<<(32*j) for j,v in enumerate(r[1:])) for r in rows]
        require(4*a==243*b,"Gram identity")
        return 0
    if "/i" in name:
        j=int(name[-5])
        h=rows[0]
        require(h[:7]==["filter","999","1099","86","30","M",str(2**(50 if j else 54))],
                "Transfer header")
        require(h[7::2]==["N","d","k","s"],"Transfer parameters")
        n=int(h[8])
        require(n%2177280==0 and 0<n<2**31,"Transfer size")
        steps(rows[1:],86,30,5)
        return n*(86+30)
    if "/b" in name or "/t" in name:
        tight=name.startswith("final/")
        j=int(Path(name).stem[1:])
        m,f,b=(124,8,"249/277") if tight else (42,20,"31/35")
        repeat=1 if tight else 9
        count=0
        for t in range(repeat):
            i=t*(len(rows)//repeat)
            h=rows[i]
            require(h[:13]==f"index {j} beta {t} b {b} m {m} f {f} M {2**49} N".split(),
                    "Bundle header")
            n=int(h[13])
            require(n%241920==0 and 0<n<2**31 and h[14]=="d","Bundle dimensions")
            steps(rows[i+1:(t+1)*(len(rows)//repeat)],m,f,10)
            count+=n*(m+f)
        require(len(rows)%repeat==0,"Bundle count")
        return count
    if "/m" in name:
        k=int(name[-5])
        n,o=(44352,768) if k==2 else (285120,255)
        require(len(rows)==2 and rows[1][0]=="norm","Four records")
        require(rows[0]==f"module {k} N {n} orbits {o} M {2**40} p 996 q 1108 m 108".split(),
                "Four header")
        return n*o*108
    require(name=="gap/g.log" and len(rows)==24,"Global file")
    count=total=0
    for (j,flag),h,t in zip([(k,f) for k in range(7) for f in range(2) if (k,f) not in
                         [(0,1),(6,0)]],rows[::2],rows[1::2]):
        n=288*comb(11,j-flag)
        o=int(h[7])
        require(t[0]=="norm" and 0<o<=n,"Global norm and orbit count")
        require(h==f"module {j} mark {flag} N {n} orbits {o} M {2**38} b 7/8 m 42".split(),
                "Global header")
        count+=n*o*42
        total+=n
    require(total==288*2048,"Block dimensions")
    return count

def compare(original,replay):
    report={}
    for name in NAMES:
        expected,h1=parse(original/name)
        rows,h2=parse(replay/name)
        require(rows==expected,name)
        canonical=("\n".join(" ".join(x) for x in rows)+"\n").encode("ascii")
        report[name]=dict(archive_sha256=h1,replay_sha256=h2,
                          exact_fields_sha256=digest(canonical),records=len(rows),
                          coordinate_updates=properties(name,rows))
    updates=sum(r["coordinate_updates"] for r in report.values())
    superseded=sum(report[f"gap/b{j}.log"]["coordinate_updates"]//9 for j in (7,8))
    info={"files":len(report),"records":sum(r["records"] for r in report.values()),
          "coordinate_updates":updates,"used_in_bound":updates-superseded,
          "superseded_by_tighter_columns":superseded,"detail":report}
    print(info["files"],"files,",info["records"],"exact records,",info["coordinate_updates"],
          "filter coordinate updates.")
    return info

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("original",type=Path,help="spectral/results")
    p.add_argument("replay",type=Path,help="spectral/work/replay or Reports/replay")
    p.add_argument("--report",type=Path)
    opts=p.parse_args()
    summary=compare(opts.original,opts.replay)
    if opts.report:
        opts.report.write_text(json.dumps(summary,indent=2)+"\n")
