"""Generate the extra independent samples for the follow-up analysis.

Pass a complete base batch, e.g. results/confirm/b. This program prints
only counts. It does not try to invert the tests or select the sample size.
"""
import collections
import sys
from design import Stream, uniform, prefix
import refined as R


def packet(rng, sizes):
    for k, count in enumerate(sizes, 1):
        if k == 1:
            letters = list(range(18))
            for _ in range(count):
                yield chr(65 + letters.pop(rng.randrange(len(letters))))
        else:
            for _ in range(count):
                yield prefix(k+18, 18, rng)


def sample(name):
    rng = Stream()
    c = collections.Counter()
    out = R.aux(name)
    with open(out+'.cheap','x') as cheap, open(out+'.ext','x') as extra:
        rows = R.loaded(name, R.base_samples(name, c), c)
        for group, j, r, z in rows:
            c['groups'] += 1
            for _ in range(R.M*R.CHEAP):
                print(uniform(rng), file=cheap)
            if R.needs(r,z):
                c['repeats'] += 1
                for _ in range(R.REPEATS-1):
                    print(r.x.decode('ascii'), *packet(rng,r.bs), file=extra)
                    c['new_prefixes'] += sum(r.bs)
    print(name, dict(c), flush=True)


if __name__ == '__main__':
    for name in sys.argv[1:]:
        sample(name)
