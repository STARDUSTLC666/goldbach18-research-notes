"""Independent finite checks. The asymptotic assertions are in the Lean files."""
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import gcd, isqrt
import json


def pruning():
    """Enumerate all disjoint families of dominoes and 2x2 rectangles on a 3x3 board."""
    n = 3
    subsets = [s for k in (1, 2) for s in combinations(range(n), k)]
    blocks = sorted(sum(1 << (n*i+j) for i, j in product(x, y))
                    for x, y in product(subsets, repeat=2) if len(x)*len(y) > 1)

    def families(k, used, tiles):
        yield used, tiles
        for i in range(k, len(blocks)):
            b = blocks[i]
            if not used & b:
                yield from families(i+1, used | b, tiles+(b,))

    families = list(families(0, 0, ()))
    fibers = [sum(1 << i for i in range(n*n) if fn(i) == j)
              for fn in (lambda i: i//n, lambda i: i%n) for j in range(n)]
    count = int.bit_count
    transitions = cascades = cases = 0
    for num, den in ((1, 3), (1, 2), (2, 3)):
        for catalog in range(1 << (n*n)):
            @cache
            def state(u):
                # Potential multiplied by den. Every comparison is exact.
                cost = den*count(u & ~catalog)
                bad = u & ~catalog
                for f in fibers:
                    v, m = den*count(u & f), num*count(catalog & f)
                    if m:
                        cost += min(v, m)
                    if v <= m:
                        bad |= u & f
                return cost, bad

            for u, tiles in families:
                cases += 1
                initial, marks = state(u)
                assert initial <= den*count(u & ~catalog)+2*num*count(catalog)
                for b in tiles:
                    fee, _ = state(u ^ b)
                    assert den*count(marks & b) <= initial-fee
                    transitions += 1
                v = u
                while True:
                    _, current = state(v)
                    b = next((b for b in tiles if b & v and
                              2*count(current & b) >= count(b)), None)
                    if b is None:
                        break
                    if 2*count(marks & b) < count(b):
                        cascades += 1
                    v ^= b
                assert den*(count(u)-count(v)) <= 2*initial
                assert all(2*count(current & b) < count(b) for b in tiles if b & v)
    assert cascades > 0
    return dict(families=len(families), catalogs=512, rates=3, cases=cases,
                single_removals=transitions, new_removals_after_recount=cascades)


def primes(n):
    sieve = bytearray([1])*(n+1)
    sieve[0:2] = b'\0\0'
    for i in range(2, isqrt(n)+1):
        if sieve[i]:
            sieve[i*i::i] = b'\0'*((n-i*i)//i+1)
    return [i for i in range(n+1) if sieve[i]]


def pairs():
    """An explicit finite window with cutoff sqrt(N)/4 and C=0."""
    out = []
    for n in (4096, 10000, 16384, 40000, 65536, 87616, 99856, 160000, 262144):
        p = primes(n-1)
        u = isqrt(n)
        factors = [i for i in p if 4*i > u and i < 4*u]
        m = {i*j for i in factors for j in factors if i <= j and i*j < n}
        assert min(factors)**2 > u
        universe = m | set(p)
        hits = {x for x in universe if n-x in universe}
        a = m-hits
        d = hits & set(p)
        # Keep failures of the sufficient finite-size condition in the record.
        if len(hits) > len(a) or len(a) > len(p):
            out.append(dict(N=n, catalog=len(m), paired=len(hits), available=len(a),
                            status='size condition not met'))
            continue
        assert len(d) <= len(a) <= len(p)
        d |= set([i for i in p if i not in d][:len(a)-len(d)])
        remaining = (set(p)-d) | a
        assert len(d) == len(a) and not a.intersection(p)
        assert all(n-x not in remaining for x in remaining)
        gap = 0
        for q in range(1, u+1):
            common = {i for i in factors if q % i == 0}
            assert len(common) <= 1
            lost_a = {x for x in a if gcd(x, q) > 1}
            if common:
                t = min(common)
                assert all(x % t == 0 and x//t in factors for x in lost_a)
            else:
                assert not lost_a
            lost_d = sum(q % x == 0 for x in d)
            gap = max(gap, abs(len(lost_a)-lost_d))
        assert gap <= u
        out.append(dict(N=n, catalog=len(m), paired=len(hits), K=len(a),
                        principal_max_gap=gap, moduli=u, status='verified'))
    assert sum(x['status'] == 'verified' for x in out) >= 3
    return out


def screening():
    """Finite residue-only example. Equal histograms give exact pairings for every q used."""
    d = {13, 17, 19, 23, 31, 37, 43, 61, 67}
    catalog = {i*j for i in primes(199) for j in primes(199) if 7 <= i <= j}
    a = set()
    for x in sorted(d):
        y = min(y for y in catalog-a if (x-y) % 60 == 0)
        a.add(y)
    qs = (2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60)
    hist = lambda s, q: Counter(x % q for x in s)
    assert all(hist(d, q) == hist(a, q) for q in qs)
    examples = []
    for budget in (0, 1, 2, 5, 8):
        z = {}
        for q in qs:
            c, h = hist(catalog, q), hist(d, q)
            z[q] = {r for r in c if h[r]*len(catalog) <= budget*c[r]}
            assert sum(h[r] for r in z[q]) <= budget
        for w in ([1]*len(qs), list(qs), [0]*(len(qs)-1)+[1]):
            def score(x):
                return sum(k for q, k in zip(qs, w) if x % q in z[q])
            assert sum(map(score, a)) <= budget*sum(w)
            for level in (2, 4, 8):
                keep = {x for x in catalog if level*score(x) < sum(w)}
                assert len(a-keep) <= level*budget
                examples.append(dict(budget=budget, weights=w, level=level,
                                     retained=len(keep), removed_true=len(a-keep)))
    assert min(r['retained'] for r in examples) < len(catalog)
    return dict(deleted=sorted(d), added=sorted(a), catalog=len(catalog), moduli=qs,
                examples=examples)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Use Python without -O.')
    print(json.dumps(dict(pruning=pruning(), pairs=pairs(), screening=screening()),
                     ensure_ascii=False, indent=2, sort_keys=True))
