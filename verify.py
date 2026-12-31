"""Check the complete file manifest, spectral inequalities and Monte Carlo results."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def check_files():
    seen = set()
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        expected, name = line.split("  ", 1)
        path = ROOT / name
        if (name in seen or path.is_symlink() or not path.is_file()
                or Path(name).is_absolute() or ".." in Path(name).parts
                or not path.resolve().is_relative_to(ROOT)):
            raise ValueError("Missing file or invalid manifest entry: " + name)
        seen.add(name)
        h = hashlib.sha256()
        with path.open("rb") as f:
            for block in iter(lambda: f.read(1 << 20), b""):
                h.update(block)
        if h.hexdigest() != expected:
            raise ValueError("SHA-256 mismatch: " + name)
    needed = {"verify.py", "spectral/verify.py", "sampling/verify.py",
              "sampling/experiment/SHA256SUMS", "sampling/figure/TV-decay.csv",
              "lean/verify.py", "lean/Cube/TheNine.lean", "lean/Cube/TheTwentySeven.lean"}
    if not needed <= seen:
        raise ValueError("Missing manifest entries")
    print(f"Verified {len(seen)} repository files.", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--files", action="store_true", help="only verify the file digests")
    mode.add_argument("--full", action="store_true",
                      help="also reconstruct the main observations from the saved cubes and solutions")
    a = p.parse_args()
    if not __debug__ or sys.version_info < (3, 10):
        p.error("Use Python 3.10 or newer with assertions enabled.")
    check_files()
    if a.files:
        return
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
    for folder, options in (("spectral", []), ("sampling", ["--full"] if a.full else [])):
        print(f"\nChecking {folder} ...", flush=True)
        subprocess.run([sys.executable, "-B", "-u", "verify.py", *options],
                       cwd=ROOT/folder, env=env, check=True)
    print("\nNumerical checks passed. Lean build and kernel replay are separate (lean/README.md).")


if __name__ == "__main__":
    main()
