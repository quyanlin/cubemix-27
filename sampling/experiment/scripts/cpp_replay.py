"""Rebuild the second reader from source and compare its exact observations."""
import os, sys, json, shlex, shutil, subprocess
from pathlib import Path
from compare_cpp import compare
if not __debug__:raise RuntimeError('Use ordinary Python without -O.')
def run():
    if Path.cwd()!=Path(__file__).resolve().parents[1]:
        raise RuntimeError('Run in the experiment directory.')
    out=Path('work')
    out.mkdir(exist_ok=True)
    i=1
    while (out/f'cpp-{i}').exists():i+=1
    out=out/f'cpp-{i}'
    out.mkdir()
    source='src/recheck_extension.cpp'
    exe=out/'recheck'
    cc=os.environ.get('CXX','clang++' if shutil.which('clang++') else 'c++')
    flags=['-lgmpxx','-lgmp']
    if shutil.which('pkg-config'):
        f=subprocess.run(['pkg-config','--cflags','--libs','gmpxx'],capture_output=True,text=True)
        if f.returncode==0:flags=shlex.split(f.stdout)
    subprocess.run([cc,'-std=c++20','-O3',source,'-o',str(exe),*flags],check=True)
    joint=json.loads(Path('precision/joint.json').read_text())['peak']
    table=json.loads(Path('precision/moments.json').read_text())
    a,b='primary26','upper27'
    lt=table[a][-1]['batches']
    ut=table[b][-1]['batches']
    assert lt[:4]==list('abcd') and ut[:2]==list('bc')
    tags=lt[:4]+ut[2:]+lt[4:]
    log=out/'verify.log'
    dest=out/'observations'
    cmd=[str(exe),'--require','--scores',str(dest),'--millionths',
         str(joint[a]['tick']),str(joint[b]['tick']),*tags]
    print('Running',*cmd,flush=True)
    with log.open('x') as file:subprocess.run(cmd,stdout=file,check=True)
    compare(log,dest)
    print('Matched both independent readers. Work directory',out)
if __name__=='__main__':run()
