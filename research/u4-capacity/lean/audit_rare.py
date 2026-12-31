"""Exact finite checks of identities used in the U4 shift argument.

No numerical test here is a substitute for the Lean asymptotic estimates.
The cutoffs in these finite checks are deliberately small, variable integers.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt, prod
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent


def prime(n):
    return n >= 2 and all(n % p for p in range(2, isqrt(n)+1))


def subsets(a):
    for k in range(len(a)+1):
        for s in combinations(a, k):
            yield frozenset(s)


def pairs(s, y):
    return {x for x in s if y-x in s}


def counts(c):
    for n in range(4, 19, 2):
        primes = {x for x in range(2,n) if prime(x)}
        composites = set(range(2,n))-primes
        for d in subsets(sorted(primes)):
            for a0 in combinations(sorted(composites), len(d)):
                a = set(a0)
                rem = primes-d
                new = rem | a
                c['equal_size_swaps'] += 1
                if not pairs(new,n):
                    c['swaps_without_target_pair'] += 1
                    assert not pairs(rem,n)
                for y in range(2,n+1,2):
                    old = pairs(primes,y)
                    keep = pairs(rem,y)
                    after = pairs(new,y)
                    lost = {x for x in d if prime(y-x)}
                    added = {x for x in a if prime(y-x) or y-x in a}
                    assert keep == old & after
                    assert old-keep == lost | {y-x for x in lost}
                    assert after-keep <= added | {y-x for x in added}
                    assert abs(len(after)-len(old)) <= 2*max(len(lost),len(added))
                    c['ordered_count_checks'] += 1
                    c['prime_midpoints_deleted'] += int(y//2 in lost)
                if n > 14:
                    continue
                for small in ((2,), (2,3), (2,3,5)):
                    def contact(x,y):
                        r = y-x
                        return prime(r) or r in a or (r>0 and all(r%p for p in small))
                    for u in (d, a):
                        targets = {n:Q(1), n+2:Q(1,3), n+4:Q(2,3), n+6:Q(1,2)}
                        hits = {y:{x for x in u if contact(x,y)} for y in targets}
                        overlaps = {x:sum(w for y,w in targets.items() if x in hits[y]) for x in u}
                        total = sum(w*len(hits[y]) for y,w in targets.items())
                        assert total == sum(overlaps.values())
                        assert len(u) <= total + sum(k<1 for k in overlaps.values())
                        blocked = {x for x in u if all(
                            not prime(y-x) and y-x not in a and any((y-x)%p == 0 for p in small)
                            for y in targets)}
                        assert blocked == u-set().union(*hits.values())
                        c['fractional_and_block_checks'] += 1


def spectral(c):
    # Multiply the linear sum by the full period to work over the integers.
    for pset in subsets([3,5,7,11]):
        subs = list(subsets(sorted(pset)))
        period = prod(pset)
        def entry(p, high, i, j):
            if high:
                return p-2 if i and j else -(p-1) if i or j else 0
            return p-1 if i and j else 0 if i or j else (p-1)**2
        for z in sorted({0,1,4,8,13,26,59,period}):
            cuts = [s for s in subs if prod(s)<=z]
            def coefficient(b):
                return sum(prod(entry(p,p in b,p in i,p in j) for p in pset)
                           for i in cuts for j in cuts)
            coeff = {b:coefficient(b) for b in subs}
            for b,v in coeff.items():
                assert abs(v) <= period*prod(3 if p in b else p-1 for p in pset)
                if prod(b)>z*z:
                    assert v==0
                c['coefficient_checks'] += 1
            for r in range(period):
                wave = {p:(p if r%p==0 else 0)-1 for p in pset}
                linear = sum(prod(-wave[p] if p in i else p-1 for p in pset) for i in cuts)
                assert linear**2 == sum(v*prod(wave[p] for p in b) for b,v in coeff.items())
                if all(r%p for p in pset):
                    assert linear == sum(prod(p-1 for p in pset-i) for i in cuts)
                    c['survival_checks'] += 1
                c['sieve_square_checks'] += 1


def windows(c):
    for a in (1, 2, 14, 29, 211, 2301, 30029, 510510):
        for length in range(65):
            ys = [y for y in range(a,a+length) if not y%2]
            for p in filter(prime,range(2,128)):
                assert sum(y%p == 0 for y in ys) <= Q(length,p)+1
                c['short_interval_checks'] += 1


def main():
    if not __debug__:
        raise RuntimeError('Use Python with assertions enabled.')
    c = Counter()
    counts(c)
    spectral(c)
    windows(c)
    out = json.dumps(dict(c),sort_keys=True,indent=2)+'\n'
    record = ROOT/'rare-checks.json'
    if record.exists():
        assert record.read_text(encoding='utf8') == out
    print(out,end='')


if __name__=='__main__':
    main()
