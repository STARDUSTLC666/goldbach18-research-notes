"""Replay the 37 finite certificates. The search code is not imported."""

import argparse
from base64 import b64decode
from collections import Counter
import csv
from hashlib import sha256
from math import gcd, isqrt
from pathlib import Path
from zlib import decompress


def read_mask(line, n, digest):
    first, compressed = line.split()
    buf = decompress(b64decode(compressed, validate=True))
    assert int(first) == n and len(buf) == (n+7)//8
    assert sha256(buf).hexdigest() == digest
    assert n % 8 == 0 or buf[-1] >> (n % 8) == 0
    return {8*i+j for i, b in enumerate(buf) if b for j in range(8) if (b >> j) & 1}


def upper(n, t, primes, row, d, a):
    ordinary = list(map(int, row['unit_moduli'].split()))
    half = list(map(int, row['half_moduli'].split()))
    moduli = ordinary+half
    assert half == ([323, 391, 437] if t == 437 else [])
    assert len(set(moduli)) == len(moduli) and all(1 <= q <= t for q in moduli)
    all_factors = set()
    twice = 0
    for q in moduli:
        ps = [p for p in range(2, q+1) if p in primes and q % p == 0]
        all_factors.update(ps)
        twice += (2 if q in ordinary else 1)*(t+len(ps))
        assert sum(gcd(x, q) != 1 for x in d) == len(ps)
        assert sum(gcd(x, q) != 1 for x in a) <= len(ps)+t
    assert len(all_factors) == int(row['prime_factors'])
    for p in all_factors:
        assert sum((2 if q in ordinary else 1) for q in moduli if q % p == 0) >= 2
    # Count complement orbits with an eligible endpoint, including the
    # case N-1 paired with 1. The forbidden midpoint is never counted.
    def eligible(x):
        return x > 1 and x not in primes and all(gcd(x, q) == 1 for q in moduli)
    hist = Counter()
    for i in range(1, n//2):
        h, k = eligible(i), eligible(n-i)
        hist[int(h)+int(k)] += 1
        assert (h or k) == ((h and i in a) or (k and n-i in a))
    assert hist[1] == int(row['single_slots']) and hist[2] == int(row['double_slots'])
    assert hist[1]+hist[2]+twice//2 == len(a)
    if half:
        integral_gap(n, t, primes, d, a, ordinary, hist[1]+hist[2])


def integral_gap(n, t, primes, d, a, ordinary, slots):
    # For any integral list, either a triangle prime is missing or the
    # list contains two distinct moduli touching the triangle.
    assert t == 437 and ordinary == [377, 341, 259, 205, 258, 47]
    # One integral list with an upper bound exactly 219 above the maximum.
    screens = ordinary+[323, 23]
    charge = lambda q: t + sum(q % p == 0 for p in range(2, q+1) if p in primes)
    assert slots+sum(map(charge, screens)) == len(a)+219
    tri = (17, 19, 23)
    marked = [q for q in range(1, t+1) if any(q % p == 0 for p in tri)]
    assert all(not all(q % p == 0 for p in tri) for q in marked)
    free = []
    for p in tri:
        keys = set()
        for x in range(2, n):
            if x % p or 2*x == n or x in primes or x in a or n-x in a:
                continue
            y = x
            y //= p
            if y > t and y in primes:
                keys.add(min(x, n-x))
        assert len(keys) >= 219
        free.append(len(keys))
    losses = {q: {x for x in a if gcd(x, q) != 1} for q in marked}
    slack = min(charge(q)+charge(r)-len(losses[q] | losses[r])
                for q in marked for r in marked if q < r)
    assert slack >= 219
    print('Ordinary screen gap', n, '219', 'marked moduli', len(marked),
          'pair slack', slack, 'free slots', free, flush=True)


def powers(n, t, a, d, lines):
    # Full ordered double sums, with the opposite sign convention from
    # the generator. All comparisons are over integers, also for nonsquares.
    total, depth = 0, 0
    for q in range(1, t+1):
        N, Q, phi, j, mass = map(int, next(lines))
        assert (N, Q) == (n, q) and 0 <= j <= 5
        c = [0]*q
        for x in a:
            c[x % q] += 1
        for x in d:
            c[x % q] -= 1
        units = [i for i in range(q) if gcd(i, q) == 1]
        assert len(units) == phi and abs(sum(c[x] for x in units)) <= t
        total += phi
        depth = max(depth, j)
        for step in range(j):
            assert sum(abs(c[x]) for x in units)**2 > n**(2**step)
            out = [0]*q
            for x in units:
                if c[x] != 0:
                    for y in units:
                        out[(x*y) % q] += c[x]*c[y]
            c = out
        assert sum(abs(c[x]) for x in units) == mass and mass**2 <= n**(2**j)
    return total, depth


def verify(src, export=None):
    if not __debug__:
        raise RuntimeError('Run without -O.')
    expected = [420*k for k in range(420, 457)]
    # Trial division, independent of the sieve used to build the witness.
    all_p = {x for x in range(2, max(expected)) if all(x % i for i in range(2, isqrt(x)+1))}
    with (src/'census-cases.csv').open(encoding='ascii') as f:
        rows = list(csv.DictReader(f))
    assert list(map(lambda row: int(row['N']), rows)) == expected
    masks = (src/'census-sets.txt').read_text(encoding='ascii').splitlines()
    proofs = iter(csv.reader((src/'census-powers.csv').read_text(encoding='ascii').splitlines()))
    assert next(proofs) == ['N', 'q', 'phi', 'j', 'mass']
    totals = count = 0
    for n, row, line in zip(expected, rows, masks, strict=True):
        t = isqrt(n)
        assert n % 2 == 0 and t == int(row['floor_sqrt'])
        p = {x for x in all_p if x < n}
        s = read_mask(line, n, row['mask_sha256'])
        assert min(s) >= 2 and max(s) < n and len(p) == len(s) == int(row['prime_count'])
        assert s.isdisjoint({n-x for x in s})
        d, a = p-s, s-p
        assert len(d) == len(a) == int(row['maximum'])
        upper(n, t, p, row, d, a)
        checks, depth = powers(n, t, a, d, proofs)
        assert (checks, depth) == (int(row['tests']), int(row['max_j']))
        if export:
            export.mkdir(parents=True, exist_ok=True)
            for key, xs in [('D', d), ('A', a)]:
                (export/f'{n}-{key}.txt').write_bytes(''.join(f'{x}\n' for x in sorted(xs)).encode('ascii'))
        totals += checks
        count += t
        print('Verified', n, len(d), checks, flush=True)
    assert next(proofs, None) is None
    print('Verified maxima in', len(rows), 'cases with', count, 'moduli and', totals, 'tests.')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--tables', type=Path, default=Path(__file__).resolve().parent)
    ap.add_argument('--export', type=Path, help='Also write all 37 pairs of sorted integer lists.')
    opts = ap.parse_args()
    verify(opts.tables, opts.export)
