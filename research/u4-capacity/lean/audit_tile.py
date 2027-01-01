"""Independent finite checks of the block and spectral identities in TILE.md.

Run with Python 3.10 or newer. Integer residue counts are exact. The direct
character sums are a numerical cross-check, with explicit tolerances below.
"""

from collections import Counter
from itertools import combinations, product
from math import cos, isclose, isqrt, log, pi, sin, sqrt
import json


def rectangular_run():
    # A finite, nonvacuous instance of the graph extraction step. All rows
    # have a 512-bit column set. The graph need not come from factor pairs.
    z, price, r, s = 512, 4, 3, 2
    d = z // price
    assert d * price == z and r <= d and s * price**r == d
    rows = [sum(1 << y for y in range(z) if (17*x + 23*y + x*y) % 31 > 1)
            for x in range(z)]
    deg = [sum((row >> y) & 1 for row in rows) for y in range(z)]
    initial = left = sum(deg)
    steps = 0
    while left > 3*z*d:
        cols = sum(1 << y for y, c in enumerate(deg) if c >= 2*d)
        assert cols.bit_count() >= d
        used = set()
        for _ in range(r):
            best, x = max(((row & cols).bit_count(), x)
                          for x, row in enumerate(rows) if x not in used)
            assert best * price >= cols.bit_count()
            used.add(x)
            cols &= rows[x]
        assert cols.bit_count() >= s
        for _ in range(s):
            bit = cols & -cols
            for x in used:
                assert rows[x] & bit
                rows[x] ^= bit
            deg[bit.bit_length()-1] -= r
            cols ^= bit
        left -= r*s
        steps += 1
    assert steps > 0 and sum(x.bit_count() for x in rows) == sum(deg) == left
    return dict(vertices=z, price=price, rows=r, columns=s, initial=initial,
                removed_rectangles=steps, uncovered=left, threshold=3*z*d)


def prime(n):
    return n >= 2 and all(n % j for j in range(2, isqrt(n)+1))


def instance():
    n = 8192
    primes = {x for x in range(2, n) if prime(x)}
    forced = {x for x in primes if x <= n//2 and n-x in primes}
    xs = [5, 11, 17, 23]
    ys = sorted(y for y in primes if y >= max(xs) and y % 3 == 1)[:30]
    tables = [(xs, ys[i:i+10]) for i in range(0, 30, 10)]
    blocks = [[x*y for x, y in product(u, v)] for u, v in tables]
    a = set().union(*blocks)
    assert len(a) == 120 and max(a) < n and not (a & primes)
    d = set(forced)
    for c in (1, 3, 5, 7):
        need = sum(v % 8 == c for v in a) - sum(v % 8 == c for v in d)
        assert need >= 0
        d.update(sorted(x for x in primes-d if x % 8 == c)[:need])
    assert len(a) == len(d) and d <= primes and min(a) >= 2
    swapped = (primes-d) | a
    assert not any(n-x in swapped for x in swapped)
    # The triangle inequality suffices for every character including
    # imprimitive ones. We choose explicit finite sizes for this exercise.
    assert 2*len(a) <= sqrt(n)*log(n)
    images, pairs, minors = {}, set(), 0
    for shift, q in enumerate((2, 4, 8)):
        f = {}
        for c in (1, 3, 5, 7):
            aa = sorted(v for v in a if v % 8 == c)
            dd = sorted(v for v in d if v % 8 == c)
            assert len(aa) == len(dd) > shift
            f.update(zip(aa, dd[shift:]+dd[:shift], strict=True))
        assert set(f) == a and set(f.values()) == d and not pairs.intersection(f.items())
        pairs.update(f.items())
        assert all(x % q == f[x] % q for x in a)
        images[q] = [[f[x] for x in b] for b in blocks]
        for u, v in tables:
            for x, z in combinations(u, 2):
                for y, w in combinations(v, 2):
                    det = f[x*y]*f[z*w] - f[x*w]*f[z*y]
                    assert det and det % q == 0
                    minors += 1
    return n, len(forced), tables, blocks, images, minors


def collisions(block, p=None):
    counts = Counter(x*y if p is None else (x*y) % p for x in block for y in block)
    if p is None:
        assert max(counts.values()) <= 16
    return sum(v*v for v in counts.values())


def exact_energy(p, added, deleted):
    v = Counter(x % p for x in added)
    v.subtract(x % p for x in deleted)
    return (p-1)*sum((v[x]-v[p-x])**2 for x in range(1, (p+1)//2))


def check_spectrum(p, tables, added, deleted, r, m):
    h = p-1
    prime_divs = [i for i in range(2, h+1) if h % i == 0 and prime(i)]
    gen = next(g for g in range(2, p) if all(pow(g, h//i, p) != 1 for i in prime_divs))
    logs = {pow(gen, j, p): j for j in range(h)}
    assert len(logs) == h
    roots = [complex(cos(2*pi*j/h), sin(2*pi*j/h)) for j in range(h)]
    def test(j, block):
        return sum(roots[(j*logs[x % p]) % h] for x in block if x % p)
    def near(a, b):
        assert isclose(a, b, rel_tol=3e-10, abs_tol=1e-6), (a, b)
    odd = range(1, h, 2)
    t = len(tables)
    vals = []
    totals = [0j]*len(odd)
    distinct = 0
    clean = 0
    for b, ((xs, ys), a, d) in enumerate(zip(tables, added, deleted, strict=True)):
        ta = [test(j, a) for j in range(h)]
        td = [test(j, d) for j in range(h)]
        assert max(abs(ta[j]-test(j, xs)*test(j, ys)) for j in range(h)) < 1e-9
        for x, ts in ((a, ta), (d, td)):
            reduced = [u for u in x if u % p != 0]
            near(sum(abs(w)**4 for w in ts), h*collisions(reduced, p))
        for j in odd:
            w = ta[j]-td[j]
            vals.append((abs(w)**2, b, j))
            totals[j//2] += w
        e = exact_energy(p, a, d)
        if clear(a+d, p):
            clean += 1
            assert e == 2*h*m
        near(2*sum(abs(ta[j]-td[j])**2 for j in odd), e)
        distinct += e
    full = exact_energy(p, sum(added, []), sum(deleted, []))
    near(2*sum(abs(w)**2 for w in totals), full)
    fourth = sum(v*v for v, _, _ in vals)
    assert fourth <= 304*p*t*m**2
    assert abs(distinct-2*t*h*m) <= sum(
        abs(exact_energy(p, a, d)-2*h*m) for a, d in zip(added, deleted, strict=True))
    marked = sorted(vals, reverse=True)[:p*t//r**2]
    exceptional = {(b, j) for _, b, j in marked}
    low = [v for v, _, _ in vals if r*v <= m]
    high = [v for v, _, _ in vals if v >= r*m]
    retained = [v for v, b, j in vals if (b, j) not in exceptional and m < r*v and v < r*m]
    omitted = [v for v, b, j in vals if (b, j) in exceptional or r*v <= m or v >= r*m]
    near(2*(sum(omitted)+sum(retained)), distinct)
    assert 2*r*sum(omitted) <= 612*p*t*m
    mid = sum(1 for v, _, _ in vals if m < 1224*v and v < 1224*m)
    narrow = sum(v for v, _, _ in vals if m < 1224*v and v < 1224*m)
    assert 1224*(distinct-2*narrow) <= 612*p*t*m
    assert full <= 4896*m*mid + 2*abs(full-distinct) + abs(full-2*h*m*t)
    if 4*clean >= 3*t:
        assert distinct >= p*t*m and p*t <= 4896*mid
    return dict(prime=p, generator=gen, clean_blocks=clean, block_character_pairs=len(vals), full_energy=full,
                sum_of_block_energies=distinct, fourth_moment=round(fourth),
                low_count=len(low), high_count=len(high), marked=len(marked),
                retained=len(retained), omitted=len(omitted), fixed_window_count=mid)


def clear(xs, p):
    residues = {min(x % p, -x % p) for x in xs}
    return 0 not in residues and len(residues) == len(xs)


def audit():
    if not __debug__:
        raise RuntimeError("Do not disable assertions")
    n, forced, tables, a, images, minors = instance()
    cap = n / log(log(n))
    market = [p for p in range(2, n) if prime(p) and cap/2 < p <= cap]
    assert market and min(market) > sqrt(n)
    r, m, t = len(tables[0][0]), len(a[0]), len(a)
    def loads(blocks):
        values = [0]*len(market)
        for b in blocks:
            base = collisions(b)
            seq = [collisions(b, p) for p in market]
            assert len(b) == m and base <= 16*m*m
            assert 0 <= sum(seq)-len(market)*base <= 3*m**4
            values = [x+y for x,y in zip(values, seq, strict=True)]
        return values
    va = loads(a)
    combined = {q: [x+y for x,y in zip(va, loads(bs), strict=True)] for q, bs in images.items()}
    cost = {p: max(v[i] for v in combined.values()) for i, p in enumerate(market)}
    bad = [p for p in market if cost[p] > 38*t*m*m]
    assert len(bad) <= len(images)*m*m
    obstructed = set(bad)
    for q, bs in images.items():
        for p in market:
            clean = sum(clear(x+y, p) for x, y in zip(a, bs, strict=True))
            if 4*clean < 3*t:
                obstructed.add(p)
    assert len(obstructed) <= 97*len(images)*m*m
    good = [p for p in market if p not in obstructed]
    # Use the common prime with the largest collision cost among the primes also passing the density check.
    worst = max((v for v in market if v not in bad), key=cost.get)
    separate = {str(q): check_spectrum(worst, tables, a, d, r, m) for q, d in images.items()}
    p = max(good, key=cost.get)
    runs = {str(q): check_spectrum(p, tables, a, d, r, m) for q, d in images.items()}
    return dict(graph=rectangular_run(), finite_swap=dict(
        N=n, C=1, cardinality=m*t, forced_small_endpoints=forced, tables=t,
        chosen_rows=r, columns=m//r, paired_minors=minors, moduli=sorted(images),
        large_primes=len(market), irregular_primes=len(bad), density_exceptions=len(obstructed), max_regular_cost=cost[worst],
        worst_regular=separate, chosen_cost=cost[p],
        chosen_prime=p, spectra=runs),
        scope="Finite identities and inequalities only. The row count is chosen for this example.")


if __name__ == '__main__':
    print(json.dumps(audit(), sort_keys=True, indent=2))
