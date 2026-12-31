"""Independent finite checks of the calculations in the U4 packing argument."""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import gcd, isqrt, tau
from cmath import exp
import json
from pathlib import Path


def primes(n):
    return {a for a in range(2, n) if all(a % j for j in range(2, isqrt(a)+1))}


def characters(q):
    """Enumerate homomorphisms on the tiny unit groups used by this test."""
    units = {r for r in range(q) if gcd(r, q) == 1}
    partial = [{1 % q: 0}]
    m = len(units)
    while set(partial[0]) != units:
        old = set(partial[0])
        v = min(units-old)
        reps = [1 % q]
        while reps[-1]*v % q not in old:
            reps.append(reps[-1]*v % q)
        end = reps[-1]*v % q
        partial = [{r*a % q: (f[r]+j*t) % m for r in old for j, a in enumerate(reps)}
                   for f in partial for t in range(m) if len(reps)*t % m == f[end]]
    assert len(partial) == m
    for f in partial:
        assert all(f[(i*j) % q] == (f[i]+f[j]) % m for i in units for j in units)
        yield [exp(1j*tau*f[r]/m) if r in f else 0j for r in range(q)]


def swap_checks():
    n = 128
    d = {5, 19, 23, 31, 61}
    a = {9, 33, 35, 51, 63}
    p = primes(n)
    assert d <= p and len(a) == len(d) and not p & a and all(2 <= x < n for x in a)
    s = (p-d) | a
    assert not any(n-x in s for x in s) and (len(a)+len(d))**2 <= n
    checked = exact_tests = 0
    for q in range(1, isqrt(n)+1):
        cs = list(characters(q))
        checked += len(cs)
        counts_d = Counter(x % q for x in d)
        counts_a = Counter(x % q for x in a)
        delta = [counts_d[r]-counts_a[r] for r in range(q)]
        transformed = [sum(c[r]*delta[r] for r in range(q)) for c in cs]
        assert max(abs(z)**2 for z in transformed) <= n+1e-9
        energy = sum(delta[r]**2 for r in range(q) if gcd(r, q) == 1)
        assert abs(sum(abs(z)**2 for z in transformed)-energy*len(cs)) < 1e-8
        assert sum(z*z for z in delta) <= 10*n
        assert sum(map(abs, delta))**2 <= 16*q*n
        for mask in range(2**q):
            assert sum(x for r, x in enumerate(delta) if mask >> r & 1)**2 <= 16*q*n
            exact_tests += 1
    # Each of the two rounds can match 31 to 51. A disjoint packing
    # cannot spend this same edge twice. These are raw residue classes.
    choices = {q: {x for x in a if (31-x) % q == 0} for q in (5, 10)}
    assert choices == {5: {51}, 10: {51}}
    return dict(N=n, moduli=isqrt(n), characters=checked, residue_unions=exact_tests,
                repeated_pair=[31, 51], pair_moduli=[5, 10],
                separate_matches=sum(map(len, choices.values())),
                distinct_pairs=len(set.union(*choices.values())))


def profile_checks():
    # Small manually chosen cutoffs test divisibility and the inversion formula.
    n, y = 255, 7
    ps = primes(y+1)
    def part(x):
        m = 1
        for p in ps:
            while x % p == 0:
                m, x = m*p, x//p
        return m
    def mob(d):
        if any(d % (p*p) == 0 for p in ps):
            return 0
        return (-1)**sum(d % p == 0 for p in ps)
    def value(r, m):
        return (7*r*r+9*m+r*m) % 17-8
    divisibility = inversions = 0
    for x in range(1, n+1):
        m = part(x)
        div = [u for u in range(1, m+1) if m % u == 0]
        for u in range(1, n+1):
            if part(u) == u:
                assert (x % u == 0) == (m % u == 0)
                divisibility += 1
        for q in range(1, 24):
            r = (n-x) % q
            total = sum(mob(j)*value(r, t//j) for t in div for j in div if t % j == 0)
            assert total == value(r, m)
            inversions += 1
    return dict(N=n, prime_cutoff=y, divisibility=divisibility, inversions=inversions)


def selection_checks():
    """Greedy step and all its inequalities, with integer arithmetic only."""
    runs = stages = used = rejected = varied = 0
    for m, k, b in ((3, 4, 8), (5, 4, 7), (6, 5, 9), (5, 7, 14)):
        qset = range(m)
        # Use cyclic shifts to guarantee distinct options even for composite k+2.
        options = [[{(d, (d, (i+q*(d+1)+q*q) % (k+2))) for d in range(b)}
                    for i in range(k)] for q in qset]
        pools = [set.union(*row) for row in options]
        assert all(len(s) == k*b for s in pools)
        t = max(Counter(e for s in pools for e in s).values())
        for order in permutations(qset):
            z = set()
            bill = [0]*m
            for j, q in enumerate(order):
                load = [len(z & s) for s in pools]
                assert sum(load) <= j*b*t
                assert k*sum(u*u for u in load) <= 4*sum(u*v for u, v in zip(load, bill))+k*j*b*b*t
                assert max(load)**2 <= 5*m*(b*t)**2
                x = [len(s & z) for s in options[q]]
                y = [sum(u*len(s & p) for u, p in zip(load, pools)) for s in options[q]]
                assert sum(x) == load[q]
                eligible = [i for i in range(k) if k*x[i] <= 2*sum(x) and k*y[i] <= 2*sum(y)]
                assert eligible
                i = min(eligible, key=lambda v: (x[v], y[v], v))
                varied += int(len(eligible) < k)
                selected = options[q][i]-z
                assert k*k*x[i]*x[i] <= 20*m*(b*t)**2
                assert len(selected)+x[i] == b and not selected & z
                used += len(selected)
                rejected += x[i]
                z.update(selected)
                for r in qset:
                    bill[r] += sum(len(s & pools[r]) for s in options[q])
                    assert bill[r] <= k*b*t
                after = [len(z & s) for s in pools]
                assert k*sum(u*u for u in after) <= (
                    4*sum(u*v for u, v in zip(after, bill))+k*(j+1)*b*b*t)
                stages += 1
            runs += 1
    assert rejected and varied
    return dict(orders=runs, rounds=stages, retained=used, discarded=rejected, restricted=varied)


def price_checks():
    # Distinct products and congruences on a separate synthetic graph.
    # Each round chooses a matching. Edges assigned earlier cannot recur.
    d, a = (5, 7, 11), (9, 15, 21)
    qs = (1, 2, 3, 4)
    used = set()
    matched = {}
    for q in qs:
        candidates = [{(s, t) for s, t in zip(d, targets) if (s-t) % q == 0}-used
                      for targets in permutations(a)]
        matched[q] = max(candidates, key=len)
        assert used.isdisjoint(matched[q])
        used.update(matched[q])
    cases = 0
    for mask in range(1, 8):
        u = [v for i, v in enumerate(d) if mask >> i & 1]
        for qm in range(1, 16):
            subset = [q for q in qs if qm >> (q-1) & 1]
            for j in range(9):
                x = {(q, s): Fraction((q+j*s) % 5, 5) for q in subset for s in u}
                y = {(q, t): Fraction((j+q*t) % 6, 6) for q in subset for t in a}
                z = {(s, t): max([Fraction(0)]+[1-x[q, s]-y[q, t] for q in subset
                                                 if (s-t) % q == 0]) for s, t in product(u, a)}
                cost = sum(x.values())+sum(y.values())+sum(z.values())
                loss = sum(len(d)-len(matched[q]) for q in subset)
                assert len(subset)*len(u) <= cost+loss
                cases += 1
    return dict(covers=cases, distinct_edges=len(used))


def main():
    if not __debug__:
        raise RuntimeError('Enable Python assertions for this check.')
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write', action='store_true', help='Regenerate the finite check record.')
    args = ap.parse_args()
    result = dict(swap=swap_checks(), profiles=profile_checks(), selection=selection_checks(),
                  prices=price_checks())
    ref = Path(__file__).with_name('packing-checks.json')
    if args.write:
        ref.write_text(json.dumps(result, sort_keys=True, indent=2)+'\n')
    assert result == json.loads(ref.read_text())
    print('Finite checks OK.', json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
