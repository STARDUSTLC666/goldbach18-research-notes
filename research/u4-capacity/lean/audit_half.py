"""Finite checks for U4 partial covers and one endpoint per prime pair.

Python 3.10+. All tests use exact integers. No zero or asymptotic test.
Run without flags to compare against the bundled reference counts.
"""
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import isqrt
from pathlib import Path
import json
import sys


def hits(side, mask):
    return sum(1 for entry in side if mask & entry)


def split(d, a):
    if not d or not a:
        return (0, 7) if not d else (7, 0)
    before = 0
    for p in (1, 2, 4):
        new = before | p
        if 2*hits(d, new) >= len(d):
            return new, 7 ^ before
        if 2*hits(a, new) >= len(a):
            return 7 ^ before, new
        before = new
    raise AssertionError('Uncovered input')


def improve(side, mask, k):
    for _ in range(k):
        old = hits(side, mask)
        if 4*old >= 3*len(side):
            break
        mask |= max((1, 2, 4), key=lambda p: hits(side, mask | p))
        assert 3*(hits(side, mask)-old) >= len(side)-old
    # k <= 3. Multiply 1/2 + k/(4*3) by 12.
    assert 12*hits(side, mask) >= (6+k)*len(side)
    return mask


def quotas():
    sides = [s for n in range(4) for s in combinations_with_replacement(range(1, 8), n)]
    total = 0
    for d, a in product(sides, repeat=2):
        left, right = split(d, a)
        assert (left & right).bit_count() <= 1
        for k in range(4):
            u, v = improve(d, left, k), improve(a, right, k)
            assert (u & v).bit_count() <= 2*k+1
            total += 1
    # One common entry may be necessary at half.
    assert all(2*hits((1,), p) < 1 or 2*hits((1,), q) < 1
               for p, q in product(range(8), repeat=2) if not p & q)
    return dict(ordered_pairs=len(sides)**2, with_quota=total)


@lru_cache(None)
def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def endpoints():
    checked = valid = diagonal = 0
    for n in range(4, 81, 2):
        r = [p for p in range(2, n) if prime(p) and prime(n-p)]
        high = {p for p in r if 2*p >= n}
        assert 2*len(high) == len(r) + int(prime(n//2))
        diagonal += int(prime(n//2))
        for bits in range(1 << len(r)):
            d = {p for i, p in enumerate(r) if (bits >> i) & 1}
            checked += 1
            if all(p in d or n-p in d for p in r):
                assert len(d) >= len(high)
                valid += 1
        assert all(p in high or n-p in high for p in r)
    return dict(even_targets=39, diagonal_targets=diagonal, subsets=checked, hitting_sets=valid)


def repair():
    checked = 0
    for m in range(21):
        for e in range(m+1):
            for high in range(m-e+1):
                for u, v in product(range(m-e, m+e+1), repeat=2):
                    for s in {max(u, high), u+high}:
                        k = min(s, v)
                        assert high <= k and m-e <= k
                        # Initial test deviation, two trims and the new deletions.
                        assert e + (v-k) + (s-u) + (s-k) <= 5*e + 2*high
                        checked += 1
    return checked


def smooth_part(x):
    assert x > 0
    original = x
    for p in (3, 5, 7):
        while x % p == 0:
            x //= p
    return original // x


def leakage():
    # Toy support and divisors. Check the set inclusion only, with no
    # assumption that the character or asymptotic size tests hold here.
    rows = (3, 5, 7)
    tested = smaller = multiple = 0
    for n in range(48, 321, 2):
        primes = {p for p in range(2, n) if prime(p)}
        high = {p for p in primes if n-p in primes and 2*p >= n}
        safe = [a for a in range(2, n//2) if not prime(a) and not prime(n-a)]
        d0 = sorted(p for p in primes if 2*p < n and n-p not in primes)
        if len(safe) < len(high)+1:
            continue
        d0 = d0[:len(safe)-len(high)]
        added = safe[:len(high)+len(d0)]
        left = primes.difference(high, d0) | set(added)
        assert len(left) == len(primes) and all(n-x not in left for x in left)
        for q in (1, 2, 5, 11):
            def label(x):
                return x % q, smooth_part(n-x)
            for r in product((0, 3, 5, 7), repeat=3):
                matched = {label(p) for p in d0 if any((n-p) % t == 0 for t in rows)}
                old, new = [], set()
                for a in added:
                    hit = [i for i, p in enumerate(rows) if (n-a) % p == 0]
                    fail = [i for i in hit if not r[i] or (n-a) % r[i] != 0]
                    old.extend((a, i) for i in fail)
                    if label(a) in matched and len(hit) == len(fail):
                        new.add(a)
                assert new <= {a for a, _ in old}
                tested += 1
                smaller += len(new) < len(old)
                multiple += len(set(a for a, _ in old)) < len(old)
    assert smaller > 0 and multiple > 0
    return dict(cases=tested, strict=smaller, repeated=multiple)


def run():
    if not __debug__:
        raise SystemExit('Run Python without -O.')
    results = dict(quotas=quotas(), endpoints=endpoints(), repair=repair(), leakage=leakage())
    path = Path(__file__).with_name('half-checks.json')
    if '--write' in sys.argv:
        path.write_text(json.dumps(results, indent=2)+'\n', encoding='utf8')
    assert results == json.loads(path.read_text(encoding='utf8'))
    print('Partial covers and endpoint repair', results, flush=True)


if __name__ == '__main__':
    run()
