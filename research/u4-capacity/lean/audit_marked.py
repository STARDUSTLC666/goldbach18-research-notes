"""Exact finite regression tests, independent of the Lean implementation."""
from fractions import Fraction as F
from itertools import combinations
from math import prod, lcm, gcd
from pathlib import Path
import json
import sys
import audit_sieve as old

ROOT = Path(__file__).resolve().parent
RESULT = ROOT / 'marked-checks.json'


def powerset(items):
    for k in range(len(items) + 1):
        yield from combinations(items, k)


def check(N, z):
    assert N % 2 == 0
    data = old.check(N, z, False)
    w = [F(0)] + list(map(F, data['coeff']))
    G = F(data['G'])
    primes = [p for p in range(2, z + 1) if old.prime(p)]
    nu = {p: 1 if N % p == 0 else 2 for p in primes}
    odds = {p: F(nu[p], p - nu[p]) for p in primes}
    family = [(s, prod((odds[p] for p in s), start=F(1)))
              for s in powerset(primes) if prod(s) <= z]
    assert sum(t for s,t in family) == G
    tags = [1] + primes
    rows = {p: [j for j in range(1, z+1) if j % p == 0 and w[j]] for p in tags}
    energy = {}
    for p in tags:
        val = F(0)
        for j in rows[p]:
            for k in rows[p]:
                m = lcm(j,k)
                # Direct congruence counts over a full joint period.
                hit = sum(x*(N-x) % m == 0 for x in range(j*k))
                val += w[j] * w[k] * F(hit, j*k)
        if p == 1:
            assert val == 1/G
        else:
            assert val == (1 + odds[p]) * sum(t for s,t in family if p in s) / G**2
            assert val <= F(6,p) / G
        energy[p] = val
    period = prod(primes)
    assert period <= 10000
    totals = {p: F(0) for p in tags}
    patterns = 0
    subsets = list(powerset(primes))
    for a in range(period):
        r = a*(N-a)
        pieces = {p: sum((w[j] for j in rows[p] if r % j == 0), start=F(0)) for p in tags}
        for p in tags:
            totals[p] += pieces[p]**2
        if gcd(a,period) != 1:
            continue
        factors = [p for p in primes if (N-a) % p == 0]
        if len(factors) > 1:
            continue
        p = factors[0] if factors else 1
        assert pieces[1] - (pieces[p] if p != 1 else 0) == 1
        for subset in subsets:
            if factors and p not in subset:
                continue
            assert 1 <= 2*(pieces[1]**2 + sum(pieces[q]**2 for q in subset))
            patterns += 1
    assert all(totals[p] == period * energy[p] for p in tags)
    return dict(N=str(N), z=z, period=period, level_condition=z**32 <= N,
                patterns_checked=patterns, energy={str(p):str(energy[p]) for p in tags})


def witness():
    N, z = 128, 5
    D, A = {5,19,23,31,61}, {9,33,35,51,63}
    P = {p for p in range(2,N) if old.prime(p)}
    assert D <= P and all(2 <= a < N and a not in P for a in A)
    assert len(D) == len(A) and (len(D)+len(A))**2 <= N
    S = (P-D) | A
    assert all(N-x not in S for x in S)
    free = {p for p in D if N-p not in P | A}
    assert free == {5,23}
    restored = S | free
    assert all(N-x not in restored for x in restored)
    factors = {str(d):[p for p in range(2,z+1) if old.prime(p) and (N-d)%p==0]
               for d in sorted(free)}
    assert factors == {'5':[3],'23':[3,5]}
    for m in range(1,12):
        count = lambda U: sum((N-x)%m == 0 for x in U)
        assert abs(count(D)-count(A)) <= len(D)+len(A)
    return dict(N=N,manual_z=z,D=sorted(D),A=sorted(A),free=sorted(free),
                small_prime_factors=factors,character_bound=len(D)+len(A))


def run():
    if not __debug__:
        raise RuntimeError('Run without -O')
    assert old.audit() == json.loads(old.RESULT.read_text())
    cases = [check(n,z) for z in (1,2,3,5,6,8,10,11,12)
             for n in (128,210,2*z**32)]
    result = dict(example=witness(),cases=cases)
    if '--write' in sys.argv:
        RESULT.write_text(json.dumps(result,indent=2)+'\n')
    assert result == json.loads(RESULT.read_text())
    print('Replayed 31 earlier cases and verified 27 marked sieve cases.')
    print('Full-period checks for all marked squares and',
          sum(c['patterns_checked'] for c in cases), 'eligible residue and prime-set combinations.')
    print('Checked the N=128 swap at the manually selected level z=5.')


if __name__ == '__main__':
    run()
