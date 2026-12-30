"""Exact finite audits of the pair maximum, integer tables, a pointwise certificate and the booster."""
from fractions import Fraction as F
from itertools import product
from math import ceil, gcd, isqrt, prod
from pathlib import Path
import json
import sys

import audit_slices as old


def peak(n, g):
    return sum(max(0, g[i] if i > 1 else 0, g[n-i]) for i in range(1, (n+1)//2))


def subsets(n):
    for mask in range(1 << (n-2)):
        s = {i for i in range(2, n) if mask >> (i-2) & 1}
        if all(n-i not in s for i in s):
            yield s


def exhaustive(n):
    # Independently enumerate all subsets, including the midpoint and N-1.
    allowed = list(subsets(n))
    assert len(allowed) == 2*3**((n-1)//2-1)
    assert {n-1} in allowed
    if n % 2 == 0:
        assert {n//2} not in allowed
    a = [F((j*n % 9)-4, 3) for j in range(4)]
    g = [[F((13*i + 7*j + j*i + n) % 19 - 9, 9) for i in range(n)] for j in range(4)]
    rhs = [ceil(n*x)+(j%2) for j, x in enumerate(a)]
    grid = [[ceil(n*x)+((i+j)%2) for i,x in enumerate(row)] for j,row in enumerate(g)]
    checks = 0
    for u in product(range(3), repeat=4):
        m = sum(u)
        if not m:
            continue
        r = sum(y*w for y,w in zip(rhs,u))
        line = [sum(w*grid[j][i] for j,w in enumerate(u)) for i in range(n)]
        score = r + peak(n, line)
        assert score == r + max(sum(line[i] for i in s) for s in allowed)
        raw = sum(y*w for y,w in zip(a,u)) + peak(n, [
            sum(w*g[j][i] for j,w in enumerate(u)) for i in range(n)])
        assert n*raw <= score <= n*raw+4*n*m
        checks += 1
    return dict(N=n, subsets=1 << (n-2), allowed=len(allowed), grid_checks=checks)


def boost():
    count = 0
    for j in range(257):
        x = F(j,256)
        v = x
        for t in range(7):
            k = 4**t
            assert 0 <= v <= 1 and k*x - k*k*x*x <= v <= k*x
            if x == 0:
                assert not v
            v = 4*v*(1-v)
            count += 1
    return count


def pointwise():
    # Exact integer table for C=0, k=0. Only the nonzero rows are needed.
    r = 5994
    n = r*r
    moduli = [5177,4727,5809,3473,5662,5977,5617,2227,5969,
              5989,4251,5885,721,5959,5917,5963,5893,5767]
    b = len(moduli)
    assert n % (1+2*b) == 0 and all(1 < q <= r for q in moduli)
    repetitions = n//(1+2*b)
    prime = bytearray([1])*n
    prime[:2] = bytes(2)
    for p in range(2,isqrt(n-1)+1):
        if prime[p]:
            prime[p*p::p] = bytes((n-1-p*p)//p+1)
    size = prime.count(1)
    factors = [[p for p in range(2,q+1) if prime[p] and q % p == 0] for q in moduli]
    assert all(prod(f)==q for f,q in zip(factors,moduli))
    assert sorted(p for row in factors for p in row) == [p for p in range(2,168) if prime[p]]
    # The chosen rows are bad once, the constant one b times, and -principal(q) once each.
    # The resulting local maximum is 1 exactly for slots hitting a composite coprime to every q.
    hit = prime.translate(bytes.maketrans(bytes([0,1]),bytes([1,0])))
    hit[0] = hit[1] = 0
    for f in factors:
        for p in f:
            hit[p::p] = bytes((n-1)//p)
    for i in list(range(2,10000))+[n//2, n-1, n-2]:
        assert hit[i] == (not prime[i] and all(gcd(i,q) == 1 for q in moduli))
    low = int.from_bytes(hit[1:n//2], 'little')
    high = int.from_bytes(hit[n-1:n//2:-1], 'little')
    peaks = (low | high).bit_count()
    assert peaks == low.bit_count()+high.bit_count()-(low & high).bit_count()
    base = b*(2*r+size)+sum(2*r-size+len(f) for f in factors)
    assert base == 4*b*r + sum(map(len,factors))
    bound = base+peaks
    assert 0 < bound < size
    score = lambda h: repetitions*n*(base-h+peaks)
    assert score(bound) == 0 and score(bound-1)>0
    return dict(N=n, sqrt=r, C=0, k=0, moduli=moduli, repetitions=repetitions, prime_count=size,
                peak=peaks, cost=base, bound=bound, integer_score=score(bound),
                score_if_one_less=score(bound-1))


def run():
    if not __debug__:
        raise SystemExit("Run without -O")
    data = dict(small=[exhaustive(n) for n in range(4,17)], booster_checks=boost(),
                certificate=pointwise())
    path=Path(__file__).with_name('global-checks.json')
    if '--write' in sys.argv:
        path.write_text(json.dumps(data,indent=2)+'\n')
    assert json.loads(path.read_text()) == data
    print('Small tests', {k:sum(d[k] for d in data['small']) for k in
                          ['subsets','allowed','grid_checks']}, 'boost',data['booster_checks'],flush=True)
    print('Integer result',data['certificate'],flush=True)
    old.run()


if __name__ == '__main__':
    run()
