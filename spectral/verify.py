"""Verify the computations in Appendix A. Use ordinary Python with assertions."""
from pathlib import Path
import argparse, os, platform, shutil, subprocess, sys
from scripts.verify_files import verify
if not __debug__:raise RuntimeError("Use Python without -O.")
if Path.cwd()!=Path(__file__).resolve().parent:
    raise RuntimeError('Start in the spectral directory.')
for k in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','VECLIB_MAXIMUM_THREADS','MKL_NUM_THREADS','BLIS_NUM_THREADS'):
    os.environ[k]='1'
os.environ['PYTHONDONTWRITEBYTECODE']='1'
def run(args,out=None):
    print('Running',*map(str,args),flush=True)
    subprocess.run(list(map(str,args)),check=True,stdout=out)

def compile_one(key):
    src=Path('checks' if key=='transports' else 'src/gap')/(key+'.cpp')
    arch=['-mcpu=native'] if platform.machine() in ('arm64','aarch64') else ['-march=native','-Isrc/portable']
    cc=os.environ.get('CXX','clang++' if shutil.which('clang++') else 'c++')
    if key=='transports':arch.append('-Wno-return-type') # unused renamed mains in the included sources
    target=Path('work')/key
    target.parent.mkdir(exist_ok=True)
    run([cc,'-std=c++20','-O3','-pthread','-fno-strict-aliasing',*arch,src,'-o',target])
    return target

def tasks(t):
    modes='results/gap/modes.dat'
    yield 'gap/long.dat',['returns',500,t]
    yield 'gap/gram.log',['gram',modes,t]
    for j in range(7):
        yield f'gap/i{j}.log',['transfer','results/modes.dat',j,t,999,86,30,50 if j else 54]
    for j in range(7,13):
        yield f'gap/b{j}.log',['bundle',modes,j,0,9,t,42,20,49]
    for j in (7,8):
        yield f'final/t{j}.log',['bundle',modes,j,0,1,t,124,8,49,'tight']
    for k in (2,4):
        yield f'gap/m{k}.log',['quartet',k,108,t]
    yield 'gap/g.log',['global',0,6,t,42]

def integrals(path):
    for line in path.read_text().splitlines():
        row=line.split()
        count={'cheb':3,'power':3,'norm':2}.get(row[0],len(row))
        assert len(row)>=count
        yield tuple(row[:count])

def match(key,path):
    expected=list(integrals(Path('results')/key))
    assert expected==list(integrals(path)),key
    return len(expected)

def rebuild(t):
    assert t>=1
    plans=list(tasks(t))
    assert len(plans)==len(set(k for k,c in plans))==20
    output=Path('work/replay')
    executables={}
    for key,cmd in plans:
        path=output/key
        path.parent.mkdir(exist_ok=True,parents=True)
        if not path.exists():
            name=cmd[0]
            if name not in executables:executables[name]=compile_one(name)
            tmp=path.with_suffix(path.suffix+'.partial')
            with tmp.open('w') as f:run([executables[name],*cmd[1:]],out=f)
            match(key,tmp)
            tmp.rename(path)
        print('Checked',match(key,path),'records in',key,flush=True)

def compare_actions():
    exe=compile_one('transports')
    with subprocess.Popen([str(exe)],stdout=subprocess.PIPE) as task:
        try:
            subprocess.run([sys.executable,'-B','checks/transports.py'],stdin=task.stdout,check=True)
        finally:
            task.stdout.close()
        assert task.wait()==0

def main():
    app=argparse.ArgumentParser(description=__doc__)
    app.add_argument('--rebuild',action='store_true',help='Recompute the integer moments and squared norms')
    app.add_argument('--threads',default=1,type=int,help='Workers within a single rebuild job, default 1')
    app.add_argument('--actions',action='store_true',help='Rebuild all three-face generator tables independently from sticker images')
    args=app.parse_args()
    verify('SHA256SUMS')
    run([sys.executable,'-B','checks/groups.py','.',*(['--cpp'] if args.actions or args.rebuild else [])])
    if args.actions or args.rebuild:compare_actions()
    if args.rebuild:rebuild(args.threads)
    for part in ('corners','two_face_rank','two_face_modes','three_faces','last_ranks'):
        run([sys.executable,'-B','checks/'+part+'.py'])
    print('All inequalities in Appendix A passed. The absolute spectral gap is 1/9.')
if __name__=='__main__':main()
