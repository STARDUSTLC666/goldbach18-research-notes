"""Exact computation for N = 420^2. Uses the standard library only."""

import argparse
from collections import Counter
from hashlib import sha256
import json
from math import gcd, prod
from pathlib import Path

from audit_relay import encode, sieve, square

N = 176400
T = 420
TARGET = 11009
SCREENS = (258, 205, 259, 341, 377, 391, 19)


def rank(x):
    # This hash just gives a reproducible ordering for breaking choices.
    return int.from_bytes(sha256(f'1/{x}'.encode('ascii')).digest()[:6], 'big') % 1000000


def cost(x):
    penalties = ((47, 3000000), (53, 2000000), (59, 800000), (61, 400000), (67, 200000))
    return rank(x) + sum(w for q, w in penalties if x % q == 0)


def priority(x):
    return (rank(x) - 600000*sum((N-x) % p == 0 for p in (11, 13, 17))
            - 300000*sum((N-x) % p == 0 for p in (19, 23, 29, 31, 37, 41, 43)))


def construct(primes):
    small = sorted(x for x in primes if x <= 43)
    mask = prod(small)
    assert prod(SCREENS) == mask
    rough = {x for x in range(2, N) if gcd(x, mask) == 1 and x not in primes and 2*x != N}
    locked = {x for x in rough if N-x not in rough}
    pairs = [(x, N-x) for x in sorted(rough) if x < N-x and N-x in rough]
    a = locked | {min(pair, key=lambda x: (cost(x), x)) for pair in pairs}
    assert len(a) == 8055
    # Each new composite is divisible by exactly one of the primes up to 43.
    for p in reversed(small):
        quota = 421 if p >= 19 else 1
        eligible = [x for x in range(p, N, p) if x not in primes and 2*x != N
                    and N-x not in rough and gcd(x, mask//p) == 1]
        for x in sorted(eligible, key=cost):
            if N-x not in a:
                a.add(x)
                quota -= 1
                if quota == 0:
                    break
        assert quota == 0
    d = {N-x for x in a if N-x in primes} | {x for x in primes if x <= T}
    for x in sorted(primes):
        if N-x in primes and N-x not in d and x not in d:
            d.add(min((x, N-x), key=lambda y: (rank(y), y)))
    forced = len(d)
    d.update(sorted(primes-d, key=lambda i: (priority(i), i))[:len(a)-len(d)])
    assert len(d) == len(a) == TARGET and d <= primes
    assert all(2 <= x < N and x not in primes for x in a)
    final = (primes-d) | a
    assert len(final) == len(primes) and not any(N-x in final for x in final)
    return d, a, dict(large_factor_composites=len(rough), singletons=len(locked),
                      two_choices=len(pairs), free_slots=len(pairs)+len(locked),
                      deletions_before_last_step=forced)


def certificate(primes, d, a):
    rough = [x for x in range(2, N) if x not in primes and 2*x != N and
             all(gcd(x, q) == 1 for q in SCREENS)]
    slots = len({min(x, N-x) for x in rough})
    upper = slots
    charges = {}
    for q in SCREENS:
        assert 1 <= q <= T
        omega = sum(q % p == 0 for p in primes if p <= q)
        bd, ba = (sum(gcd(q, x) > 1 for x in s) for s in (d, a))
        assert bd == omega and ba == bd + T
        upper += omega + T
        charges[q] = [bd, ba]
    assert upper == len(d) == len(a)
    return dict(slots=slots, principal_nonunit_counts_D_A=charges, upper=upper)


def powers(d, a):
    log = ['q,phi,principal_abs,squarings,mass,bound\n']
    depths = Counter()
    count = 0
    for q in range(1, T+1):
        row = [0]*q
        for x in d:
            row[x % q] += 1
        for x in a:
            row[x % q] -= 1
        phi = 0
        for x in range(q):
            if gcd(x, q) == 1:
                phi += 1
            else:
                row[x] = 0
        principal = abs(sum(row))
        bound = T
        for j in range(4):
            mass = sum(map(abs, row))
            if mass <= bound:
                break
            assert j < 3, q
            row = square(row)
            bound = bound**2
        assert mass <= bound and principal <= T
        log.append(f'{q},{phi},{principal},{j},{mass},{bound}\n')
        depths[j] += 1
        count += phi
    assert count == 53656
    return ''.join(log).encode('ascii'), dict(tests=count, depths=dict(sorted(depths.items())))


def convolution(x, y):
    # Coefficients of the product count ordered pairs. No base-65536 carry.
    assert min(len(x), len(y)) < 65536

    def packed(s):
        buf = bytearray(2*N)
        for i in s:
            buf[2*i] = 1
        return int.from_bytes(buf, 'little')

    raw = (packed(x)*packed(y)).to_bytes(4*N, 'little')
    out = [u+256*v for u, v in zip(raw[::2], raw[1::2])]
    assert sum(out) == len(x)*len(y) and max(out) <= min(len(x), len(y))
    return out


def residue_counts(c, q):
    return [sum(c[a::q]) for a in range(q)]


def offsets(primes, d, a):
    k, h = len(a), len(primes)
    s = (primes-d) | a
    new = convolution(a, s)
    old = convolution(d, primes)
    assert new[N] == 0
    # Concrete small-modulus comparison. The chosen M is only for this example.
    m = prod((2, 3, 5, 7, 11, 13, 17))
    worst = (0, 0, 0)
    reference = {}
    for t in range(1, T+1):
        g = gcd(t, m)
        if g not in reference:
            reference[g] = residue_counts(old, g)
        worst = max(worst, max((abs(t*b - g*reference[g][j % g]), t, j)
                                for j, b in enumerate(residue_counts(new, t))))
    # Here the asymptotic prime interval is below sqrt(N). Use a separate
    # finite band above the square root to test disjointness and summation.
    band = sorted(p for p in primes if T < p <= 500)
    popular = set()
    checked = []
    for p in band:
        b = residue_counts(new, p)
        error = max(abs(p*x-k*h) for x in b)
        assert error*2 < k*h
        line = range(N % p, 2*N, p)
        rich = {y for y in line if y != N and 12*N*new[y] >= k*h}
        assert sum(new[y] for y in line if y != N) == b[N % p]
        assert all(0 < abs(y-N) <= N and (y-N) % p == 0 for y in rich)
        assert popular.isdisjoint(rich)
        popular.update(rich)
        local = sum(new[y] for y in rich)
        assert 4*p*local >= k*h and 2*p*local <= 3*k*h
        assert h <= 4*p*len(rich)
        checked.append([p, error, b[N % p], len(rich), local])
    assert all(y % 2 == 0 for y in popular)
    return dict(exact_target_before=old[N], exact_target_after=new[N], normalization=k*h,
                model_modulus=m, worst_absolute_scaled_error_t_residue=worst,
                separate_prime_band=[421, 500], primes=len(band), distinct_sums=len(popular),
                representations=sum(new[y] for y in popular), min_count=min(new[y] for y in popular),
                per_prime_fields=['p', 'max_scaled_error', 'class_N', 'popular_sums', 'popular_pairs'],
                per_prime=checked)


def run(out=None):
    assert N == T*T
    primes = {x for x, value in enumerate(sieve(N)) if value}
    d, a, details = construct(primes)
    bound = certificate(primes, d, a)
    log, tests = powers(d, a)
    data = {'echo-D.txt': encode(d), 'echo-A.txt': encode(a), 'echo-powers.csv': log}
    result = dict(N=N, C=0, tolerance=T, primes=len(primes), optimum=len(d),
                  construction=details, capacity=bound, convolution_checks=tests,
                  offsets=offsets(primes, d, a),
                  sha256={k: sha256(v).hexdigest() for k, v in data.items()})
    data['echo-checks.json'] = (json.dumps(result, indent=2)+'\n').encode('ascii')
    if out:
        out.mkdir(parents=True, exist_ok=True)
        for name, buf in data.items():
            (out/name).write_bytes(buf)
    else:
        for name, buf in data.items():
            assert buf == Path(__file__).with_name(name).read_bytes(), name
    return result


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O.')
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--out', type=Path, help='Regenerate the witness and integer tables in this directory.')
    result = run(ap.parse_args().out)
    print('Maximum', result['optimum'], 'check count', result['convolution_checks']['tests'],
          'distinct sums in the separate band', result['offsets']['distinct_sums'])
