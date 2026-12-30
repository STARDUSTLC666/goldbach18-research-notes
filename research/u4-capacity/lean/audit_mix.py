"""Independent finite comparisons using integer counts and exact rational arithmetic."""
from collections import Counter
from fractions import Fraction as F
from itertools import product, combinations_with_replacement
from math import ceil, gcd, isqrt
from pathlib import Path
import json
import sys

import audit_pairs as old


def count_vector_checks():
    families = grids = packets = 0
    for r in range(4):
        profiles = list(product((-1, 0, 1), repeat=r))
        weights = list(product((0, 1, 2), repeat=r))
        def dot(w, x):
            return sum(i * j for i, j in zip(w, x))
        for a, b in combinations_with_replacement(profiles, 2):
            # For two profiles the only interior breakpoint is 1/2.
            def excess(x, m):
                return sum(max(0, x*i+(m-x)*j) for i, j in zip(a, b))
            primal = min(excess(x, 2) for x in range(3))
            dual = max(min(dot(w, a), dot(w, b)) for w in weights)
            assert primal == dual
            families += 1
            for e in (F(1, 2), F(1), F(3, 2), F(2)):
                cap = ceil((2*r+1)/e)
                m = max(1, ceil((r/e)**2))
                if primal >= 2*e:
                    w = next(w for w in weights if min(dot(w, a), dot(w, b)) >= 2*e)
                    t = [ceil(F(cap*y, 2)) for y in w]
                    assert all(0 <= y <= cap for y in t)
                    assert min(dot(t, a), dot(t, b)) >= r+1
                    grids += 1
                else:
                    assert min(excess(x, m) for x in range(m+1)) < 2*m*e
                    packets += 1
    return dict(families=families, integer_prices=grids, integer_mixtures=packets)


def slots():
    checks = 0
    for m in range(1, 10):
        for ax, bx, cx in product(range(m+1), repeat=3):
            if ax+bx+cx > m:
                continue
            # Number of low-only, high-only, both and neither choices.
            dx = m-ax-bx-cx
            a, b = ax+cx, bx+cx
            spill = max(0, a+b-m)
            assert spill == max(0, cx-dx)
            assert 0 <= a-spill and a-spill+b <= m
            for f, g in product(range(-2, 3), repeat=2):
                assert (a-spill)*f + b*g <= a*f+b*g+2*spill
                checks += 1
    return checks


def unit_bounds(x, y):
    values = []
    for q in range(1, 12):
        left, right = [Counter(n % q for n in s) for s in (x, y)]
        values.append(sum(abs(left[i]-right[i]) for i in range(q) if gcd(i, q) == 1))
    return values


def example():
    n = 128
    p = {x for x in range(2, n) if old.prime(x)}
    a = {4, 9, 15, 21, 25, 27, 33, 35, 39, 45, 51, 63}
    d = {19, 31, 61, 67, 83, 89, 97, 101, 103, 107, 109, 113}
    s, t = p|a, p-d
    assert a.isdisjoint(p) and d <= p and len(a) == len(d) == 12
    assert len(p) == 31 and len(s) == 43 and len(t) == 19
    assert (len(s)-len(p))**2 > n and (len(t)-len(p))**2 > n
    def conflicts(x):
        return sorted([i, n-i] for i in x if i <= n-i and n-i in x)
    assert len(conflicts(s)) == 9
    counts = Counter(s) + Counter(t)
    assert all(counts[i]+counts[n-i] <= 2 for i in range(1, n//2))
    assert not counts[n//2]
    assert max(unit_bounds(a,d))**2 < 4*n
    d1, a1 = {19,31,61,113,107,103}, {9,33,35,15,21,25}
    result = []
    for di, ai in ((d1, a1), (d-d1, a-a1)):
        z = (p-di)|ai
        bounds = unit_bounds(ai, di)
        assert not conflicts(z) and len(z) == len(p) and len(di) == len(ai) == 6
        assert max(bounds)**2 < n
        result.append(dict(deleted=sorted(di), added=sorted(ai), unit_bounds=bounds))
    assert Counter((p-d1)|a1) + Counter((p-(d-d1))|(a-a1)) == counts
    return dict(N=n, sizes=[len(p),len(s),len(t)], conflicts=conflicts(s),
                twice_avg_bounds=unit_bounds(a,d), rounded=result)


def run():
    if not __debug__:
        raise SystemExit("Run without -O")
    data = dict(price_checks=count_vector_checks(), slot_checks=slots(), example=example())
    path = Path(__file__).with_name("mix-checks.json")
    if "--write" in sys.argv:
        path.write_text(json.dumps(data, indent=2)+'\n')
    assert json.loads(path.read_text()) == data
    print("Exact mixture checks", data["price_checks"], data["slot_checks"], flush=True)
    print("Two valid decompositions at N=128", data["example"], flush=True)
    if "--write" not in sys.argv:
        old.run()


if __name__ == "__main__":
    run()
