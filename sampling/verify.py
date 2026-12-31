"""Verify Appendix B. The default starts at the saved observations."""
from pathlib import Path
from decimal import Decimal
import argparse
import csv
import json
import os
import sys
import subprocess

BASE = Path(__file__).resolve().parent

def run(folder,*args):
    print('Checking',folder,*args,flush=True)
    subprocess.run([sys.executable,'-B',*args],cwd=BASE/folder,check=True)

def check_estimates():
    def read(name):
        return json.loads((BASE/'experiment'/'precision'/name).read_text())
    moments=read('moments.json')
    peak=read('joint.json')['peak']
    assert peak['required_per_side']==2*10**(peak['k']+2)==2*10**13
    assert read('article-upper27.json')['counts']['trigger27']==489
    for name,n,mean,compare,limit in [('primary26',104448,'0.2733','>','0.259082'),
                                       ('upper27',4672,'0.2357','<','0.249473')]:
        row=moments[name][-1]
        assert row['n']==peak[name]['passing']['n']==n
        assert row['target_met'] and Decimal(row['SE'])<=Decimal('0.0018')
        assert format(Decimal(row['mean']),'.4f')==mean
        assert format(Decimal(row['SE']),'.4f')=='0.0018'
        assert Decimal(peak[name]['bound'])==Decimal(limit)
        print(name,'sample size',n,'estimate',mean,'SE 0.0018','one-sided limit',compare,limit)
    assert Decimal(peak['primary26']['bound'])>Decimal('0.25')>Decimal(peak['upper27']['bound'])
    with (BASE/'figure'/'TV-decay.csv').open(newline='') as f:
        data=list(csv.DictReader(f))
    assert [int(r['n']) for r in data]==list(range(1,46))
    assert all(0<=Decimal(r['lower'])<=Decimal(r['upper'])<=1 for r in data)
    assert all(r['lower']==r['upper'] for r in data[:15])
    assert Decimal(data[25]['lower'])>Decimal('.25')>Decimal(data[26]['upper'])
    print('Both plotted estimates cross 1/4 between moves 26 and 27.')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--full", action="store_true",
                   help="replay main solutions and reconstruct the two adjusted observations")
    p.add_argument("--figure", action="store_true",
                   help="also replay the figure witnesses and prefix draws (NumPy and C++20)")
    p.add_argument("--cpp", action="store_true",
                   help="also run the independent 54-sticker reader (C++20 and GMP)")
    args = p.parse_args()
    if not __debug__ or sys.version_info < (3, 10):
        p.error("Use Python 3.10 or newer with assertions enabled.")
    for k in ("OPENBLAS", "OMP", "MKL", "BLIS", "VECLIB_MAXIMUM"):
        os.environ[k + "_NUM_THREADS"] = "1"
    os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
    run(".", "check_stickers.py", *(["--full"] if args.full else []))
    run("figure", "scripts/check_numerical_curve.py")
    run("experiment", "scripts/check_article.py")
    run("experiment", "scripts/verify_extension.py", *([] if args.full else ["--quick"]))
    if args.full:
        for script in ("assert_limits.py", "article_numbers.py"):
            run("experiment", "scripts/" + script)
        run("experiment", "scripts/integer_check.py", "precision")
        run(".", "check_sampling.py", "experiment")
    if args.figure:
        run("figure", "decay/replay_numerical.py")
        run("figure", "decay/check_piece_scores.py")
        run("figure", "decay/verify_witnesses.py", "--slots")
    if args.cpp:
        run("experiment", "scripts/cpp_replay.py")
    check_estimates()
    print("All requested sampling checks passed.", flush=True)


if __name__ == "__main__":
    main()
