"""Exact finite sanity checks for the row-dependent sieve, independent of Lean."""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import product
import json
from math import gcd, isqrt, lcm, prod
from pathlib import Path


def primes(z):
    return [p for p in range(2, z + 1) if all(p % i for i in range(2, isqrt(p) + 1))]


def crt(values):
    m = prod(values)
    return sum((m // p) * pow(m // p, -1, p) * y for p, y in values.items()) % m


def rules(ps):
    for u in product(*(range(p) for p in ps)):
        for v in product(*(range(p) for p in ps)):
            if u[0] == v[0]:
                yield dict(zip(ps, u)), dict(zip(ps, v))


def models():
    ps = primes(5)
    period = prod(ps)
    checked = pointwise = 0
    empty = 0
    for u, v in rules(ps):
        shift = crt({p: -u[p] for p in ps})
        target = crt({p: v[p] - u[p] for p in ps})
        assert target % 2 == 0
        assert all((target % p == 0) == (u[p] == v[p]) for p in ps)
        empty += target == 0
        # Some targets and shifts are made much larger than the sample interval.
        shift += period * 10**50
        target += period * 10**80
        hits = 0
        for i in range(period):
            direct = all(i % p not in (u[p], v[p]) for p in ps)
            y = i + shift
            assert direct == (gcd(y * (y - target), period) == 1)
            hits += direct
            pointwise += 1
        assert hits == prod(p - len({u[p], v[p]}) for p in ps)
        checked += 1
    return dict(tables=checked, tests=pointwise, all_coincident=empty)


def moments():
    checks = rectangles = 0
    for z in (2, 3, 5, 7, 10, 12):
        ps = primes(z)
        ds = [d for d in range(1, z + 1) if all(d % (p*p) for p in ps)]
        hist = Counter(lcm(*a) for a in product(ds, repeat=4))
        for d, mult in hist.items():
            assert d <= z**4 and all(d % (p*p) for p in ps)
            tau = 2**sum(d % p == 0 for p in ps)
            assert mult <= tau**4
            for target in (0, 2, 30, 10**60 + 22):
                roots = sum(r * (r - target) % d == 0 for r in range(d))
                assert roots <= tau
                b = 10**42 + 7
                length = z**4 + 31
                hits = sum((r+b)*(r+b-target) % d == 0 for r in range(length))
                assert hits*d <= 2*length*tau
                checks += 1
    for n in range(1, 100):
        for m in range(1, n + 1):
            h = (n-1)//m+1
            points = {(i % m, i // m) for i in range(n)}
            assert len(points) == n and all(j < h for _, j in points)
            assert n <= m*h <= 2*n
            rectangles += 1
    return dict(lcm_and_roots=checks, rectangles=rectangles)


def inverse_rows():
    ps = primes(11)
    inputs = [n for n in range(1, 800) if gcd(n, prod(ps)) == 1]
    checked = masked = complete = 0
    for m in range(1, 26):
        phi = sum(gcd(x, m) == 1 for x in range(m))
        for r in range(m):
            row = [n for n in inputs if n % m == r]
            for sample in (row, row[::3], row[:1], []):
                seen = {p: {n % p for n in sample} for p in ps}
                totals = Counter()
                for x in range(m):
                    u, v = {}, {}
                    for p in ps:
                        if m % p == 0:
                            masked += 1
                            u[p] = v[p] = -x % p
                        else:
                            inv = pow(m, -1, p)
                            missing = set(range(1, p)) - seen[p]
                            y = min(missing) if p > 2 and missing else 0
                            u[p], v[p] = -r*inv % p, (y-r)*inv % p
                            assert (u[p] == v[p]) == (p == 2 or not missing)
                            complete += not missing
                    for n in sample:
                        i = n // m
                        ok = all(i % p not in (u[p], v[p]) for p in ps)
                        if gcd(i + x, m) == 1:
                            assert ok
                        totals[n] += ok
                    checked += 1
                assert all(totals[n] >= phi for n in sample)
    return dict(rows_with_shift=checked, masked=masked, complete=complete)


def excess():
    # The charges here are synthetic rational test data for the max/sum identity.
    ps = primes(3)
    options = list(rules(ps))
    cases = 0
    for m in (1, 2, 3):
        values = []
        for r in range(m):
            row = [n//m for n in range(27) if n % m == r and n % 7 != 2]
            scores = [Fraction(0)]
            for u, v in options:
                kept = sum(all(i % p not in (u[p], v[p]) for p in ps) for i in row)
                price = prod(Fraction(p, p-1) for p in ps if u[p] == v[p])
                scores.append(kept - price * Fraction(r+1, 2))
            values.append(scores)
        assert sum(map(max, values)) == max(map(sum, product(*values)))
        cases += prod(map(len, values))
    return dict(choices=cases)


def pruning():
    tested = 0
    for mask in range(2**10):
        sample = {i + 1 for i in range(10) if mask >> i & 1}
        for a in range(4):
            w = {p: Fraction(2*a+1, p-1) for p in primes(11)}
            erased = set()
            for p in w:
                cells = [{n for n in sample if n % p == j} for j in range(1, p)]
                if min(map(len, cells)) <= w[p]:
                    erased.update(min(cells, key=len))
            assert len(erased) <= sum(w.values())
            remainder = sample - erased
            for p in w:
                if all(any(n % p == j for n in remainder) for j in range(1, p)):
                    assert all(sum(n % p == j for n in sample) > w[p] for j in range(1, p))
            tested += 1
    return dict(samples=tested)


def main():
    if not __debug__:
        raise RuntimeError('Enable Python assertions for this check.')
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write', action='store_true', help='Regenerate the finite check record.')
    args = ap.parse_args()
    result = dict(crt=models(), moments=moments(), rows=inverse_rows(), envelope=excess(),
                  pruning=pruning())
    ref = Path(__file__).with_name('filters-checks.json')
    if args.write:
        ref.write_text(json.dumps(result, sort_keys=True, indent=2)+'\n')
    assert result == json.loads(ref.read_text())
    print('Finite checks OK.', json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
