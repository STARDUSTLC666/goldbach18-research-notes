"""Check finite support, recovery and repair calculations. No L-zeros are tested."""

import bisect
import itertools
import json
import math
from pathlib import Path
import sys

import audit_zero


def prime(n):
    return n >= 2 and all(n % d for d in range(2, math.isqrt(n) + 1))


def log_floor(t):
    # Bound exp(1) between the Taylor sum through degree 21 and
    # that sum plus 1/(21*21!). For e^p <= t, compare integers only.
    lo = bisect.bisect_right(E_LO, t) - 1
    hi = bisect.bisect_right(E_HI, t) - 1
    assert lo == hi and 0 <= lo < len(E_LO) - 1
    return lo


DEN = math.factorial(21) * 21
NUM = sum(DEN // math.factorial(i) for i in range(22))
# Ceilings for positive integer arguments avoid floating-point comparisons.
E_LO = [(NUM**i + DEN**i - 1) // DEN**i for i in range(251)]
E_HI = [((NUM+1)**i + DEN**i - 1) // DEN**i for i in range(251)]


def checks():
    limit = 2048
    primes = [p for p in range(2, limit) if prime(p)]
    ps = set(primes)
    factors = {p*q: (p, q) for p in primes for q in primes if p < q and 4*p*q <= limit}
    out = dict(evens=0, marked_primes=0, marked_products=0, layouts=0, restored=0)
    first = None
    for n in range(4, limit+1, 2):
        out['evens'] += 1
        p0, p1 = log_floor(n), log_floor(n**32)
        band = [p for p in primes if p0 < p <= p1 and n % p]
        def tag(x):
            return next((p for p in band if (n-x) % p == 0 and n-x > p), None)
        initial = {p for p in primes if p < n}
        reps = {p for p in initial if n-p in initial}
        # This finite interval contains no non-represented target.
        assert reps
        free = {p for p in initial if n < 64*p and 2*p <= n and tag(p)}
        new = {a for a in factors if n < 4096*a and 4*a <= n and tag(a)}
        for a in new:
            u, v = factors[a]
            # v <= 32 sqrt(n) <= 32 sqrt(n) log(n) in this finite sample.
            assert u < v and u*v == a and v*v <= 32**2*n and p0 >= 1
        for x in free | new:
            assert n-x not in ps and n-x not in new
            p = tag(x)
            assert math.gcd(n,p) == 1 and p in ps and (n-x) % p == 0
        assert not (free & reps)
        out['marked_primes'] += len(free)
        out['marked_products'] += len(new)
        k = min(len(free), len(new) - len(reps))
        if k < 1:
            continue
        restored = set(sorted(free)[:k])
        d = reps | restored
        a = set(sorted(new)[:len(d)])
        assert len(d) == len(a) and d <= initial and not a & initial
        s = (initial - d) | a
        assert all(n-x not in s for x in s)
        assert {p for p in d if n-p not in initial and n-p not in a} == restored
        s |= restored
        assert all(n-x not in s for x in s)
        # Crude character bound via the triangle inequality for this example.
        assert 2*len(d) <= math.isqrt(n)*p0**20
        out['layouts'] += 1
        out['restored'] += k
        if first is None:
            first = dict(N=n, deleting=sorted(d), adding=sorted(a), restorable=sorted(restored),
                         tags=[[x, tag(x)] for x in sorted(a | restored)])
    assert first
    return out, first


def repair():
    # U and V are the two rounded sets; R consists of mandatory deletions.
    # Verify the worst loss due to taking unions and trimming to equal size.
    count = 0
    for e in range(1, 9):
        for m in range(2*e, 7*e + 1):
            for u, v in itertools.product(range(m-e, m+e+1), repeat=2):
                for r in range(e+1):
                    for common in range(min(u, r)+1):
                        s = u + r - common
                        k = min(s, v)
                        assert r <= k and m-e <= k
                        assert v-k + e + (s-u) + (s-k) <= 7*e
                        count += 1
    return count


def run():
    if not __debug__:
        raise SystemExit('Use Python without -O.')
    totals, first = checks()
    data = dict(support=totals, example=first, repairs=repair())
    path = Path(__file__).with_name('fixed-checks.json')
    if '--write' in sys.argv:
        path.write_text(json.dumps(data,indent=2)+'\n')
    assert json.loads(path.read_text()) == data
    print('Fixed exponent checks', data, flush=True)
    if '--write' not in sys.argv:
        audit_zero.run()


if __name__ == '__main__':
    run()
