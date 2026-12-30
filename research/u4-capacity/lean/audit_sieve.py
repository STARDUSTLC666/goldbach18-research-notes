"""Exact rational checks of the finite Selberg identities and the padding example."""
from fractions import Fraction as F
from math import gcd, isqrt, lcm, prod
from pathlib import Path
import json
import sys

RESULT = Path(__file__).with_name('sieve-checks.json')


def prime(n):
    return n >= 2 and all(n % p for p in range(2, isqrt(n) + 1))


def witness():
    N = 128
    D, A = {3, 5, 19, 31, 61}, {9, 33, 35, 51, 63}
    P = {p for p in range(2, N) if prime(p)}
    assert D <= P and len(A) == len(D) == 5 and not P & A
    assert all(2 <= a < N for a in A)
    S = (P - D) | A
    assert all(N - x not in S for x in S)
    pairs = [[d, N-d] for d in sorted(P) if d <= N-d and N-d in P]
    active = {d for d in D if N-d in P | A}
    free = D - active
    assert free == {3, 5}
    assert all(N - x not in S | free for x in S | free)
    # Every Dirichlet character value has norm at most one.
    limit = len(D) + len(A)
    assert limit ** 2 <= N
    return dict(N=N, D=sorted(D), A=sorted(A), original_pairs=pairs,
                active=sorted(active), free=sorted(free), after_size=len(S),
                restored_size=len(S | free), character_bound=limit)


def check(N, z, enumerate_weight):
    assert N % 2 == 0 and z >= 1
    P = [p for p in range(2, z + 1) if prime(p)]
    I = range(1, z+1)
    factors = {d: [p for p in P if d % p == 0] for d in I}
    mu = {d: (-1)**len(factors[d]) if prod(factors[d]) == d else 0 for d in I}
    nu = {p: 1 if N % p == 0 else 2 for p in P}
    g = {d: prod((F(nu[p], p) for p in factors[d]), start=F(1)) for d in I}
    h = {d: abs(mu[d])*prod((F(nu[p], p-nu[p]) for p in factors[d]), start=F(1))
         for d in I}
    G = sum(h.values())
    assert G >= 1
    w = {d: mu[d] * sum(h[j] for j in I if j % d == 0) / (G * g[d]) for d in I}
    assert w[1] == 1 and all(abs(w[d]) <= 1 for d in I)
    for a in I:
        assert sum(w[d]*g[d] for d in I if d % a == 0) == mu[a]*h[a]/G
    E = F(0)
    entries = 0
    for d in I:
        for e in I:
            if not w[d]*w[e]:
                continue
            entries += 1
            m = lcm(d, e)
            # Direct count on the whole period d*e, independent of CRT.
            freq = F(sum(r*(N-r) % m == 0 for r in range(d*e)), d*e)
            assert freq == prod((F(nu[p], p) for p in P if m % p == 0), start=F(1))
            assert freq == g[d]*g[e]*sum(1/h[a] for a in I if gcd(d,e) % a == 0)
            E += w[d]*w[e]*freq
    assert E == 1/G
    result = dict(N=str(N), z=z, valid_level=z**32 <= N, checked_entries=entries,
                  G=str(G), energy=str(E), coeff=[str(w[d]) for d in I])
    if enumerate_weight:
        def W(n):
            return sum(w[d] for d in I if n*(N-n) % d == 0)**2
        period = prod(P)
        assert period <= 600000
        assert sum(W(i) for i in range(period)) == period * E
        assert all(W(p) == 1 for p in range(z+1, N-z) if prime(p) and prime(N-p))
        result['period_checked'] = period
    return result


def audit():
    if not __debug__:
        raise SystemExit('Run without -O')
    examples = [check(n, z, True) for n in (128, 196, 210, 1024) for z in (3, 6, 10, 13)]
    # Large integers exercise the actual level condition z^32 <= N.
    examples += [check(k*z**32, z, False) for z in (8, 13, 17, 24, 31) for k in (2, 30, 210)]
    return dict(witness=witness(), cases=examples)


if __name__ == '__main__':
    result = audit()
    if '--write' in sys.argv:
        RESULT.write_text(json.dumps(result, indent=2) + '\n')
    assert result == json.loads(RESULT.read_text())
    print('N=128. Restorable deletions 3 and 5. Every character gap <= 10.')
    print('31 exact rational sieve checks. 15 satisfy the level condition. 16 full-period checks.')
    print('Finite checks do not establish the asymptotic certificate input.')
