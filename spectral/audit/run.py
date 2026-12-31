"""Independent checks on Appendix A and on the interface to Lean.

Run from any directory. This checks the archived recurrence outputs.
The optional --returns recomputes all 501 return counts using a different
recurrence. Use ../verify.py --rebuild to recompute the original jobs.
"""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
SPEC = HERE.parent


def run(script, *args, cwd=HERE):
    print("\nRunning", script, flush=True)
    subprocess.run([sys.executable, "-B", "-u", script, *map(str, args)],
                   cwd=cwd, check=True)


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--returns", action="store_true",
                   help="also recompute the return moments by non-backtracking walks")
    p.add_argument("--threads", type=int, default=1, help="workers for --returns")
    a = p.parse_args()
    if a.threads < 1:
        p.error("Use at least one thread.")
    for k in ("OPENBLAS", "OMP", "MKL", "BLIS", "VECLIB_MAXIMUM"):
        os.environ[k + "_NUM_THREADS"] = "1"
    with tempfile.TemporaryDirectory(prefix="cube-audit-") as temp:
        columns = Path(temp) / "columns.jsonl"
        run("verify.py", "--actions", cwd=SPEC)
        run("check_actions.py", SPEC, "--cpp")
        run("check_words.py", SPEC, "--read", HERE/"Reports/tables.json.gz")
        run("check_subtractions.py", SPEC)
        run("check_ranges.py", SPEC)
        run("check_corners.py", SPEC, "--columns", columns)
        run("check_factor.py", SPEC, columns)
        run("check_modes.py", SPEC, "--direct")
        run("check_moments.py", SPEC)
        run("check_filters.py", SPEC)
        run("check_records.py", SPEC/"results", HERE/"Reports/replay")
        if a.returns:
            run("check_returns.py", SPEC, "--threads", a.threads)
    print("\nIndependent spectral checks passed.", flush=True)


if __name__ == "__main__":
    main()
