"""Exact finite tests of common masks and simultaneous peeling.

The models test counting and fixed points. They do not assume that the toy
inputs satisfy the asymptotic hypotheses of the U4 problem.
"""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import product
import json
from math import gcd, isqrt, prod
from pathlib import Path


def masks():
    """All residue masks at 2, 3, 5, plus probes sharing prime divisors."""
    n = 4513
    y = 5
    ps = (2, 3, 5)
    a = {x for x in range(n) if ((x*17 + x*x) % 31) < 7}
    d = {x for x in range(n) if ((x*23 + 3) % 37) < 7}
    # For k <= 2 all leaves have modulus at most 7*y^2.
    def variation(m):
        count = Counter(x % m for x in d)
        count.subtract(x % m for x in a)
        return max(map(abs, count.values()), default=0)
    tol = max(1, max(variation(m) for m in range(1, 7*y*y+1)))
    mask = lambda s: sum(1 << x for x in s)
    da, aa = mask(d), mask(a)
    all_x = (1 << n)-1
    rows = {(m, r): mask(range(r, n, m)) for m in range(1, 8) for r in range(m)}
    subsets = {p: [sum(rows[p, r] for r in range(p) if t >> r & 1)
                   for t in range(1 << p)] for p in ps}
    unsigned = signed = costs = 0
    for indices in product(*(range(1 << p) for p in ps)):
        kept = all_x
        freq = []
        for t, p in zip(indices, ps):
            kept &= ~subsets[p][t]
            freq.append(Fraction(t.bit_count(), p))
        density = prod(1-x for x in freq)
        growth = prod(1+2*x for x in freq)
        for (m, r), row in rows.items():
            block = kept & row
            count = block.bit_count()
            gap = abs((block & da).bit_count() - (block & aa).bit_count())
            for k in range(3):
                main = Fraction(n, m * (2**k))
                assert gap <= growth * (main + tol*y**k)
                signed += 1
                if gcd(m, 30) == 1:
                    assert abs(count - density*Fraction(n,m)) <= growth * (main + y**k)
                    unsigned += 1
        # Insert one previously absent class. All other factors stay unchanged.
        for j, (p, t) in enumerate(zip(ps, indices)):
            for r in range(p):
                if t >> r & 1:
                    continue
                new = list(freq)
                new[j] = Fraction((t | 1 << r).bit_count(), p)
                assert sum(new)-sum(freq) == Fraction(1,p)
                left = kept & ~rows[p,r]
                assert kept.bit_count() == left.bit_count() + (kept & rows[p,r]).bit_count()
                costs += 1
    return dict(tables=prod(map(len, subsets.values())), signed=signed,
                unsigned=unsigned, changes=costs, tolerance=tol)


def prime(x):
    return x > 1 and all(x % d for d in range(2, isqrt(x)+1))


def grid():
    # Edges labelled by residues modulo 5, 7, 3. Four form a cycle,
    # four more feed into it. Use different numbers on the two sides.
    edges = [(1,1,1),(1,2,2),(2,1,2),(2,2,1),
             (2,3,1),(3,3,2),(3,4,1),(4,4,2)]
    dels, adds = [], []
    for e in edges:
        def ok(n):
            return (n % 5, n % 7, n % 3) == e
        d = next(n for n in range(11, 2000) if prime(n) and ok(n))
        a = next(r*s for r in range(11, 300) if prime(r)
                 for s in range(r, 300) if prime(s) and ok(r*s))
        dels.append(d)
        adds.append(a)
    return dels, adds


def fixed_points():
    """Two first primes, three possible second primes, b=0 and positive quota <1."""
    dels, adds = grid()
    vals = dels+adds
    assert len(set(vals)) == 16
    queries = []
    for n in vals:
        required = []
        for p in (5, 7):
            options = []
            for q in (3, 5, 7):
                if p == q:
                    continue
                groups = []
                for z in range(1, q):
                    for start in (0, 8):
                        groups.append(sum(1 << i for i in range(start, start+8)
                                          if vals[i] % p == n % p and vals[i] % q == z))
                if all(groups):
                    options.append(groups)
            required.append(options)
        queries.append(required)

    def peel(s):
        return sum(1 << i for i, needs in enumerate(queries) if s >> i & 1
                   and all(any(all(s & group for group in groups) for groups in opts)
                           for opts in needs))

    # Independent test for closure using sets and explicit residue coverage.
    def closed(s):
        x = {v for i, v in enumerate(vals) if s >> i & 1}
        for p in (5, 7):
            for y in {v % p for v in x}:
                if not any(q != p and all(all(any(v in x and v % p == y and v % q == u
                                                  for v in side) for u in range(1, q))
                                         for side in (dels, adds)) for q in (3, 5, 7)):
                    return False
        return True

    size = 1 << len(vals)
    union = [0]*size
    stable = nonempty = 0
    distribution = Counter()
    for s in range(size):
        # Directly form the union of all closed subpairs by subset recursion.
        if closed(s):
            union[s] = s
            stable += 1
        else:
            bits = s
            while bits:
                bit = bits & -bits
                union[s] |= union[s ^ bit]
                bits ^= bit
        x = s
        steps = 0
        while (y := peel(x)) != x:
            assert y & x == y and y.bit_count() < x.bit_count()
            steps += 1
            x = y
        assert steps <= s.bit_count()
        assert x == union[s]
        nonempty += bool(x)
        distribution[steps] += 1
    assert max(distribution) >= 3 and nonempty > 0
    full = union[-1]
    trace = []
    x = size-1
    while True:
        trace.append([(x & 255).bit_count(), (x >> 8).bit_count()])
        y = peel(x)
        if y == x:
            break
        x = y
    assert x == full
    return dict(inputs=size, closed=stable, nonempty=nonempty, full_trace=trace,
                distribution={str(i): distribution[i] for i in sorted(distribution)},
                deletions=dels, additions=adds,
                final_deletions=[v for i, v in enumerate(dels) if full >> i & 1],
                final_additions=[v for i, v in enumerate(adds) if full >> (i+8) & 1])


def main():
    if not __debug__:
        raise RuntimeError('Enable Python assertions for this check.')
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write', action='store_true', help='Regenerate the finite check record.')
    args = ap.parse_args()
    result = dict(masks=masks(), peeling=fixed_points())
    ref = Path(__file__).with_name('peeling-checks.json')
    if args.write:
        ref.write_text(json.dumps(result, sort_keys=True, indent=2)+'\n')
    assert result == json.loads(ref.read_text())
    print('Finite checks OK.', json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
