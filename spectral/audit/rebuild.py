"""Controlled independent replay from an extracted manuscript archive.

Run on a fresh extraction for a full recomputation. This uses the paper's
unaltered C++ programs, compiling them locally. All work stays under the
extraction. On macOS it watches for memory pressure and aborts the current
child if memory is tight. A retry checks completed files and resumes.
"""
from __future__ import annotations
import argparse
import importlib.util
from pathlib import Path
import os
import re
import subprocess
import sys
import time
from datetime import datetime,timezone

def log(*args):
    print(datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M:%S UTC"), *args, flush=True)

def available():
    if sys.platform!="darwin":
        return None
    text=subprocess.check_output(["/usr/bin/vm_stat"],text=True)
    match=re.search(r"page size of (\d+)",text)
    if match is None:
        raise RuntimeError("Unsupported vm_stat output")
    d={k:int(v) for k,v in re.findall(r"^([^:\n]+):\s*(\d+)\.",text,re.M)}
    scale=int(match[1])/2**30
    return (sum(d[k] for k in ("Pages free","Pages inactive","Pages speculative"))*scale,
            d["Pages occupied by compressor"]*scale, d["Swapouts"]*scale)

def low(m):
    return m is not None and m[0]<5

def run_watch(cmd,stream,stdin=None):
    start=time.monotonic()
    old=available()
    if low(old):
        raise RuntimeError("Low available memory before launch")
    if old is not None:
        log("free + inactive + speculative, compressor, cumulative swapouts (GiB)",
            *(f"{v:.3f}" for v in old))
    child=subprocess.Popen([str(x) for x in cmd],stdout=stream,stdin=stdin)
    last=start
    try:
        while True:
            try:
                rc=child.wait(timeout=5)
                break
            except subprocess.TimeoutExpired:
                now=available()
                if now is None:
                    continue
                if low(now) or (now[2]>old[2]+0.25 and now[0]<9):
                    raise RuntimeError("Memory pressure. Partial output retained.")
                if time.monotonic()-last>=90:
                    last=time.monotonic()
                    log("watch GiB",*(f"{v:.3f}" for v in now))
                old=now
    finally:
        if child.poll() is None:
            child.terminate()
            child.wait()
    if rc:
        raise subprocess.CalledProcessError(rc,cmd)
    return round(time.monotonic()-start,2)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("spectral",type=Path)
    p.add_argument("--threads",type=int,default=1)
    a=p.parse_args()
    if not __debug__ or a.threads<1:
        raise RuntimeError("Run with assertions enabled and at least one worker.")
    folder=a.spectral.resolve()
    os.chdir(folder)
    sys.path.insert(0,str(folder))
    spec=importlib.util.spec_from_file_location("replay_archive",folder/"verify.py")
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    mod.verify("SHA256SUMS")
    log("Worker threads",a.threads)
    plans=list(mod.tasks(a.threads))
    if len(plans)!=20 or len(set(k for k,_ in plans))!=20:
        raise RuntimeError("Wrong archive")
    output=Path("work/replay")
    binaries={}
    for index,(key,cmd) in enumerate(plans,1):
        path=output/key
        path.parent.mkdir(exist_ok=True,parents=True)
        status="existing"
        if not path.exists():
            name=cmd[0]
            if name not in binaries:
                binaries[name]=mod.compile_one(name)
            tmp=path.with_suffix(path.suffix+".partial")
            while tmp.exists():
                tmp=tmp.with_suffix(tmp.suffix+".retry")
            log("Starting",index,key)
            with tmp.open("x") as stream:
                seconds=run_watch([binaries[name],*cmd[1:]],stream)
            mod.match(key,tmp)
            tmp.rename(path)
            status=f"fresh {seconds}s"
        log("Matched",index,key,mod.match(key,path),"records",status)
    log("All 20 moment and norm files matched in their exact integer fields.")

if __name__=="__main__":
    main()
