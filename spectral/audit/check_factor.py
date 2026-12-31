"""Read back a saved corner witness and sum the rational rank-one matrices."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import json
from hashlib import sha256
import os
import argparse
from gmp_flags import gmp_flags
from check_actions import load,require
from check_corners import matrix

WITNESS="44020d4826e8bb83052147fad664558753fcc5669142cd2fcacb45dd78737e8d"

def check(folder,path):
    moves,_=load(folder)
    a,d=matrix(moves)
    n=len(a)
    data=path.read_bytes()
    require(sha256(data).hexdigest()==WITNESS,"factor fingerprint")
    with TemporaryDirectory() as temp:
        tmp=Path(temp)
        exe=tmp/"checksum"
        source=Path(__file__).with_name("factor_sum.cpp")
        subprocess.run([os.environ.get("CXX","c++"),"-std=c++20","-O3",str(source),
                        *gmp_flags("gmpxx"),"-o",str(exe)],check=True)
        with (tmp/"input").open("w+") as f:
            print(n,288,d,file=f)
            for row in a:
                print(*row,file=f)
            for line in data.splitlines():
                pos,p,q,z=json.loads(line)
                require(len(z)==n-pos and q>0 and p>0,"witness row")
                print(pos,p,q,*z,file=f)
            f.seek(0)
            subprocess.run([str(exe)],stdin=f,check=True)

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("spectral",type=Path)
    ap.add_argument("witness",type=Path)
    a=ap.parse_args()
    check(a.spectral,a.witness)
