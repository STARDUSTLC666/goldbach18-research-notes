"""Small exact checks of the pair inequalities, the mask support and tagged divisors."""
from itertools import combinations, product
from math import gcd, isqrt
from pathlib import Path
import json
import sys

import audit_global as old


def prime(x):
    return x >= 2 and all(x % t for t in range(2, isqrt(x) + 1))


def powerset(s):
    return (set(t) for length in range(len(s) + 1) for t in combinations(sorted(s), length))


def check(n):
    domain = set(range(2, n))
    primes = {p for p in domain if prime(p)}
    pairs = {p for p in primes if p < n - p and n - p in primes}
    masks = [{p for p in primes if p <= 7 and gcd(n, p) == 1},
             {p for p in primes if p <= 3}, {2}, set()]
    rows = [[((x * (i + 2) + x*x + n) % 13) - 6 for x in range(n)] for i in range(4)]
    counts = dict(subsets=0, relaxed=0, peak=0, weights=0, clean=0, eligible_shapes=0)
    self_pairs = {n // 2} if n % 2 == 0 and n // 2 in primes else set()
    for s in powerset(domain):
        counts["subsets"] += 1
        inside = {x for x in s if n - x in s}
        missing = {i for i in pairs if i not in s and n - i not in s}
        both = {i for i in pairs if i in s and n - i in s}
        if len(s) == len(primes):
            deleted = primes - s
            touched = {p for p in deleted if n - p in primes}
            assert len(deleted) == len(s - primes)
            if not inside:
                counts["eligible_shapes"] += 1
                assert not both and self_pairs <= deleted
                assert pairs - missing == {i for i in pairs if (i in deleted) != (n-i in deleted)}
            for u in powerset(pairs):
                assert len(u - both) <= len(touched)
                if len(u) >= 3 * len(touched) + 1:
                    assert len(s - primes) + n * len(u & missing) <= n * len(u & both)
                    counts["weights"] += 1
        if inside <= primes:
            counts["relaxed"] += 1
            for f in rows:
                charge = {i: max(0, min(f[i], f[n - i])) for i in pairs}
                a = sum(f[x] for x in s) + sum(charge[i] for i in missing)
                b = old.peak(n, f) + sum(charge[i] for i in both)
                assert a <= b + sum(f[x] for x in s if x * 2 == n)
                counts["peak"] += 1
        if not inside:
            for aux in masks:
                removed = {x for x in domain if any(x % p == 0 for p in aux)}
                # Include every possible new point, even if its coefficient could vanish.
                support = (s | {x for x in domain if any((n - x) % p == 0 for p in aux)}) - removed
                assert all(n - x not in support for x in support)
                counts["clean"] += 1
    return counts


def tagged():
    count = 0
    for n in range(4, 161):
        ps = [p for p in (2, 3, 5, 7, 11) if gcd(p, n) == 1]
        for q in range(1, isqrt(n) + 1):
            for u, v in product(ps, repeat=2):
                m = q*u*v
                for d in range(isqrt(n) + 1, m + 1):
                    if m % d == 0:
                        assert d % u == 0 or d % v == 0
                        count += 1
    return count


def run():
    if not __debug__:
        raise SystemExit("Run without -O")
    checks = [check(n) for n in range(4, 17)]
    totals = {key: sum(row[key] for row in checks) for key in checks[0]}
    data = dict(sizes=list(range(4, 17)), details=checks, totals=totals, tagged=tagged())
    path = Path(__file__).with_name("pairs-checks.json")
    if "--write" in sys.argv:
        path.write_text(json.dumps(data, indent=2) + '\n')
    assert json.loads(path.read_text()) == data
    print("Pairs", totals, "tagged divisors", data["tagged"], flush=True)
    if "--write" not in sys.argv:
        old.run()


if __name__ == "__main__":
    run()
