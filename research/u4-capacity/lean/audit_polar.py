"""Exact, standard-library cross-checks for the finite separation criterion."""
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt, gcd
from hashlib import sha256
import json


def sieve(n):
    prime = bytearray([1])*n
    prime[:2] = b'\0\0'
    for p in range(2, isqrt(n)+1):
        if prime[p]:
            prime[p*p::p] = bytes(len(prime[p*p::p]))
    return prime


def free(n, primes, deleted):
    assert deleted <= primes
    keep = primes - deleted
    assert all(n-k not in keep for k in keep)
    return {k for k in range(2, n) if k not in primes and k+k != n and n-k not in keep}


def reward(n, pool, g):
    by_pair = {}
    for k in pool:
        pair = min(k, n-k)
        by_pair[pair] = max(by_pair.get(pair, 0), g(k))
    return sum(by_pair.values())


def large():
    n = 176400
    t = isqrt(n)
    assert n == t*t
    mask = sieve(n)
    primes = {p for p in range(2, n) if mask[p]}
    base = sorted(p for p in primes if p <= t)
    # Independent trial division for every prime appearing as a factor.
    assert base == [p for p in range(2, t+1) if
                    all(p % i for i in range(2, isqrt(p)+1))]
    deleted = {p for p in primes if p % 4 == 1}
    pool = free(n, primes, deleted)
    chosen = set()
    uses = [0]*(t+1)
    for k in sorted(pool):
        if n-k in chosen:
            continue
        p = next(p for p in base if k % p == 0)
        if p*p <= t:
            continue
        q = k//p
        if q not in primes:
            continue
        assert q >= p and p in primes and q in primes
        if uses[p] >= t or q <= t and uses[q] >= t:
            continue
        chosen.add(k)
        uses[p] += 1
        if p != q and q <= t:
            uses[q] += 1
        if len(chosen) == len(deleted):
            break
    assert len(chosen) == len(deleted) == 8001
    assert all(k in pool and n-k not in chosen for k in chosen)
    swapped = (primes-deleted) | chosen
    assert all(n-k not in swapped for k in swapped)

    # Recheck every principal character using gcd directly, ignoring uses[].
    gaps = []
    for q in range(1, t+1):
        x = sum(gcd(k, q) == 1 for k in chosen)
        y = sum(gcd(k, q) == 1 for k in deleted)
        gaps.append(abs(x-y))
    assert max(gaps) <= t
    small = [p for p in base if 2 < p <= 19]
    def chi(k):
        return (0, 1, 0, -1)[k % 4]
    assert all(chi(a*b) == chi(a)*chi(b) for a,b in product(range(4), repeat=2))
    def g(k):
        return chi(k) + sum(gcd(k, q) == 1 for q in small) - len(small)
    left = sum(map(g, deleted))
    best = reward(n, pool, g)
    # Independent count, without evaluating g. Positive scores have residue 1 mod 4.
    positives = {k for k in pool if k % 4 == 1 and all(k % p for p in small)}
    assert all(n-k not in positives for k in positives)
    assert best == len(positives)
    assert left == len(deleted)-len(deleted.intersection(small))
    cost = (1+len(small))*t
    assert left-best-cost == 335
    return dict(N=n, C=0, threshold=t, deletions=len(deleted), additions=len(chosen),
                additions_sha256=sha256(''.join(str(k)+'\n' for k in sorted(chosen)).encode()).hexdigest(),
                tested_principal=len(gaps), max_principal=max(gaps),
                first_max_modulus=1+gaps.index(max(gaps)), moduli=small, chi4_gap_on_chosen=
                abs(sum(map(chi,deleted))-sum(map(chi,chosen))), candidates=len(pool),
                deleted_score=left, pair_maximum=best, error_cost=cost, strict_margin=left-best-cost)


def small():
    n = 16
    primes = {i for i, p in enumerate(sieve(n)) if p}
    d = {5, 7, 13}
    pool = free(n, primes, d)
    # All characters modulo 1, 2, 3, 4 are real. The principal character
    # modulo 4 agrees with the principal character modulo 2.
    periods = ((1,), (0, 1), (0, 1, 1), (0, 1, -1), (0, 1, 0, -1))
    chars = [lambda i, p=p: p[i % len(p)] for p in periods]
    def discrepancy(x):
        return max(abs(sum(f(i)*v for i,v in x.items())-sum(map(f,d))) for f in chars)
    legal = [s for m in range(len(pool)+1) for s in combinations(sorted(pool), m)
             if all(n-i not in s for i in s)]
    opt = min(discrepancy(dict.fromkeys(s,1)) for s in legal if len(s)==len(d))
    frac = {4:F(1,2),9:F(1),10:F(1),15:F(1,2)}
    assert frac.keys() <= pool and sum(frac.values()) == len(d)
    assert all(v+frac.get(n-i, 0)<=1 and v>=0 for i,v in frac.items())
    def g(i):
        return chars[1](i)+chars[2](i)-1
    # Two tests give a matching lower bound for every fractional solution.
    lower = F(sum(map(g,d))-reward(n,pool,g), 2)
    assert lower == discrepancy(frac) == F(3,2) and opt == 2
    checked = 0
    for row in product((-1,0,1), repeat=len(chars)):
        for b in range(-3,4):
            def value(i):
                return b+sum(a*f(i) for a,f in zip(row,chars))
            actual = max(sum(map(value,s)) for s in legal)
            assert reward(n,pool,value) == actual
            assert sum(map(value,d)) <= actual + lower*sum(map(abs,row))
            checked += 1
    return dict(N=n, deleted=sorted(d), candidates=sorted(pool), legal_sets=len(legal),
                integer_min=opt, fractional_min=str(lower), comparisons=checked,
                fractional={str(i):str(v) for i,v in frac.items()})


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O.')
    print(json.dumps(dict(integrality=small(), nonprincipal=large()), indent=2))
