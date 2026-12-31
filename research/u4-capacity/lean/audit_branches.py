"""Small exact checks of the counting steps in the U4 branch argument.

The integer models exercise finite implications, not the asymptotic hypotheses.
"""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json
from math import gcd, lcm
from pathlib import Path
from random import Random


def incidence():
    n = 47
    moduli = range(1, 7)
    count = 0
    for residues in product(*(range(m) for m in moduli)):
        rows = [set(range(r, n, m)) for m, r in zip(moduli, residues)]
        hits = Counter(x for row in rows for x in row)
        total = 0
        for m, u in enumerate(rows, 1):
            for d, v in enumerate(rows, 1):
                overlap = len(u & v)
                joint = lcm(m, d)
                assert joint <= n and overlap * joint <= 2 * n
                if overlap:
                    assert len({x % joint for x in u & v}) == 1
                total += overlap
        assert sum(x*x for x in hits.values()) == total
        count += 1
    return count


def matching(dels, adds, moduli):
    pairs = {d: set() for d in dels}
    domains = []
    loss = 0
    for i, m in enumerate(moduli):
        remaining = set(adds)
        match = {}
        for d in sorted(dels):
            options = [a for a in remaining if (a-d) % m == 0 and a not in pairs[d]]
            if options:
                a = min(options)
                match[d] = a
                remaining.remove(a)
                pairs[d].add(a)
        failed = dels - match.keys()
        assert all(a in pairs[d] or (a-d) % m for a in remaining for d in failed)
        diff = Counter(d % m for d in dels) - Counter(a % m for a in adds)
        cap = sum(diff.values()) + m*i
        assert len(failed) <= cap
        loss += cap
        domains.append(match)
    common = set.intersection(dels, *(set(t) for t in domains))
    assert len(dels-common) <= loss
    for t, m in zip(domains, moduli):
        assert len({t[d] for d in common}) == len(common)
        assert all(t[d] in adds and (d-t[d]) % m == 0 for d in common)
    assert all(len({t[d] for t in domains}) == len(moduli) for d in common)
    return len(common)


def repeated():
    count = 0
    all_items = set(range(1, 9))
    moduli = [1, 2, 3, 1, 2, 1]
    for k in range(5):
        for subset in combinations(all_items, k):
            dels = set(subset)
            for other in combinations(sorted(all_items-dels), k):
                for last in (2, 6):
                    matching(dels, set(other), moduli[:last])
                    count += 1
    retained = matching(set(range(120)), set(range(120, 240)), moduli)
    # An equal supply in every row need not make the greedy common domain full.
    assert 120 - sum(i*m for i, m in enumerate(moduli)) <= retained < 120
    return dict(small=count, large_retained=retained)


def adaptive():
    primes = (3, 5, 7)
    sample = {x for x in range(1, 211) if gcd(x, 105) == 1}
    # Choose a nonzero mark or skip each prime. Each second table omits the first prime.
    def tables(keys):
        return [dict(zip(keys, r)) for r in product(*(range(p) for p in keys))
                if r.count(0) <= 1]
    def mask(elements):
        return sum(1 << n for n in elements)
    universe = mask(sample)
    def hits(table):
        return mask(n for n in sample if any(y and n % p == y for p, y in table.items()))
    second = [[hits(a) for a in tables([q for q in primes if q != p])] for p in primes]
    checked = 0
    strict = 0
    for root in tables(primes):
        a, b, c = (mask(n for n in sample if n % p == root[p]) for p in primes)
        hit = hits(root)
        missed = universe & ~hit
        for x, y, z in product(*second):
            i, j, k = a & ~x, b & ~y, c & ~z
            failed = missed | i | j | k
            ready = hit & (~a | x) & (~b | y) & (~c | z)
            assert failed == universe & ~ready
            cost = missed.bit_count() + i.bit_count() + j.bit_count() + k.bit_count()
            assert failed.bit_count() <= cost
            strict += failed.bit_count() < cost
            checked += 1
    assert strict
    return dict(tables=checked, multiple_failures=strict)


def mass():
    rng = Random(1901)
    primes = (2, 3, 5, 7, 11, 13, 17, 19)
    pool = [n for n in range(1, 3800) if all(n % p for p in primes)]
    checked = thin = rich = 0
    for j in range(24):
        sample = {n for n in pool if rng.randrange(24) <= j}
        even = 2 * (j+1)
        for m in (1, 2, 3, 5, 9, 10, 11, 14, 15, 21, 35):
            units = [r for r in range(m) if gcd(m, r) == 1]
            phi = len(units)
            w = {q: Fraction(24+j, q-1) + Fraction(q, 7) for q in primes}
            removed = 0
            bad = set()
            sparse_total = 0
            for r in units:
                row = {n for n in sample if n % m == r}
                drop = set()
                enough = set()
                for q in primes:
                    counts = Counter(n % q for n in row)
                    y = min(range(1, q), key=lambda z: counts[z])
                    if counts[y] * phi <= w[q]:
                        drop.update(n for n in row if n % q == y)
                    else:
                        enough.add(q)
                assert len(drop) * phi <= sum(w.values())
                removed += len(drop)
                left = row-drop
                good = {q for q in enough if q > 3 and even % q and m % q}
                full = {q for q in primes if len({n % q for n in left}) == q-1}
                assert full <= enough
                charged = full | {q for q in primes if q == 2 or m % q == 0}
                allowed = {q for q in primes if q <= 3 or even % q == 0 or m % q == 0}
                assert charged <= allowed | good
                if len(good) <= 2:
                    bad.update(row)
                    sparse_total += len(row)
                    thin += bool(row)
                else:
                    rich += 1
                    for q in good:
                        assert all(phi * sum(n % q == z for n in row) > w[q]
                                   for z in range(1, q))
                checked += 1
            assert len(bad) == sparse_total
            assert removed <= sum(w.values())
    assert thin and rich
    return dict(unit_rows=checked, nonempty_sparse=thin, rich=rich)


def balanced():
    count = 0
    # A quota of four permits at most one miss per copy. -1 denotes no miss.
    for size in range(5, 9):
        for copies in range(1, 6):
            for failures in product(range(-1, size), repeat=copies):
                strong = sum(2*(copies-failures.count(n)) >= copies for n in range(size))
                assert size < 2*strong
                count += 1
    return count


def main():
    if not __debug__:
        raise RuntimeError('Enable Python assertions for this check.')
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write', action='store_true', help='Regenerate the finite check record.')
    args = ap.parse_args()
    result = dict(incidence=incidence(), adaptive=adaptive(), repeated=repeated(),
                  mass=mass(), balanced=balanced())
    ref = Path(__file__).with_name('branches-checks.json')
    if args.write:
        ref.write_text(json.dumps(result, sort_keys=True, indent=2)+'\n')
    assert result == json.loads(ref.read_text())
    print('Finite checks OK.', json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
