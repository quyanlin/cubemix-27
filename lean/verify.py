"""Rebuild every local Lean source in a fresh directory and audit the axioms.

Direct mode (offline installation)
    python3 -B verify.py --lean /path/to/lean --deps /path/to/compiled/dependencies

Lake mode, with dependencies already available
    lake env python3 -B verify.py

Only precompiled dependencies are reused. The project's own .olean files are
never on the importer path ahead of the fresh build. Each source is compiled
after all its local imports. Finally replay every safe declaration in a
separate process starting from the non-project imports only.
"""
from __future__ import annotations
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = {"Rubik.theNine", "Rubik.lower26", "Rubik.upper27", "Rubik.crossing"}
IMPORT = re.compile(r"^import\s+(Cube(?:\.\w+)*)\s*$", re.M)
NO_SHORTCUTS = re.compile(r"\b(sorry|admit|sorryAx|axiom|native_decide|unsafe|implemented_by|extern|run_tac|opaque)\b")

def fail(s):
    raise SystemExit(s)

def plan():
    files = [ROOT/"Audit.lean", ROOT/"Cube.lean", *sorted((ROOT/"Cube").rglob("*.lean"))]
    src = {".".join(p.relative_to(ROOT).with_suffix("").parts):p for p in files}
    visited, done, order = set(), set(), []
    def visit(k):
        if k in done:
            return
        if k in visited or k not in src:
            fail("Circular or missing import " + k)
        visited.add(k)
        p = src[k]
        text = p.read_text(encoding="utf-8")
        bad = NO_SHORTCUTS.search(text)
        if bad:
            fail(f"Review {bad.group()} in {p.name}")
        for dep in IMPORT.findall(text):
            visit(dep)
        order.append(p.relative_to(ROOT))
        done.add(k)
    visit("Audit")
    if done != set(src):
        fail("Unimported local sources " + str(sorted(set(src)-done)))
    return order

def audit(text):
    expected = set(re.findall(r"^#print axioms (\S+)", (ROOT/"Audit.lean").read_text(), re.M))
    seen = set()
    for name, deps in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text):
        axioms = set(filter(None, map(str.strip, deps.split(","))))
        if axioms - ALLOWED:
            fail(f"{name} uses unexpected axioms {sorted(axioms - ALLOWED)}")
        seen.add(name)
    seen.update(re.findall(r"'([^']+)' does not depend on any axioms", text))
    if seen != expected or not REQUIRED.issubset(seen):
        fail(f"Missing or unexpected audit entries {sorted(seen ^ expected | (REQUIRED - seen))}")
    print("Checked", len(seen), "declarations. Only standard Lean axioms were used.")

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", default="lean")
    ap.add_argument("--deps", default=os.environ.get("LEAN_PATH", ""))
    ap.add_argument("--out", type=Path, help="Optional new, empty build path to keep")
    a = ap.parse_args()
    os.chdir(ROOT)
    env = os.environ.copy()
    version = subprocess.check_output([a.lean, "--version"], text=True).strip()
    print(version)
    if "version 4.19.0," not in version:
        fail("Use the toolchain pinned in lean-toolchain.")
    paths = plan()
    helper = Path("Tools/Kernel.lean")
    hashes = {p:hashlib.sha256(p.read_bytes()).hexdigest() for p in [*paths,helper]}
    with tempfile.TemporaryDirectory(prefix="cube-lean-") as tmp:
        out = Path(tmp) if a.out is None else a.out.resolve()
        if a.out is not None:
            out.mkdir(parents=True, exist_ok=False)
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (str(out), a.deps)))
        env["LEAN_NUM_THREADS"] = "2"
        for p in paths:
            print(hashes[p], p, flush=True)
            op = out / p.with_suffix(".olean")
            op.parent.mkdir(parents=True, exist_ok=True)
            res = subprocess.run([a.lean, "-j2", "-DautoImplicit=false", "-DwarningAsError=true",
                                  "-o", str(op), str(p)],
                                 text=True, capture_output=True, env=env)
            print(res.stdout, end="")
            print(res.stderr, end="", file=sys.stderr)
            if res.returncode:
                fail(f"Compilation failed in {p}")
            if p.name == "Audit.lean":
                audit(res.stdout)
        print(hashes[helper], helper, flush=True)
        prefix = subprocess.check_output([a.lean,"--print-prefix"],text=True).strip()
        cmd = [a.lean, "-j2", "-DautoImplicit=false", "-DwarningAsError=true",
               "--run", str(helper), prefix, *(str(out / p.with_suffix(".olean")) for p in paths)]
        replay = subprocess.run(cmd,env=env,capture_output=True,text=True)
        print(replay.stdout,end="")
        print(replay.stderr,end="",file=sys.stderr)
        if replay.returncode or replay.stderr or "Kernel replay passed." not in replay.stdout:
            fail("Separate Lean kernel replay failed.")
    if any(hashlib.sha256(p.read_bytes()).hexdigest() != h for p,h in hashes.items()):
        fail("Source changed during verification. Rebuild from scratch.")
    print("Clean build passed for", len(paths), "Lean proof and audit files.")

if __name__ == "__main__":
    main()
