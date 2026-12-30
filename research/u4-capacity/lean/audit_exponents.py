"""Small exact checks for the progression and finite conductor arguments."""

from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, isqrt, prod
from pathlib import Path
import json
import sys
import audit_threshold


def divisors(n):
    low = [d for d in range(1,isqrt(n)+1) if n%d == 0]
    return set(low) | {n//d for d in low}


def conductors():
    examples = closures = visits = 0
    largest = (0,0)
    for root in (1,3,7,14,32):
        for k in range(4):
            for P in combinations([2,3,5,7,11], k):
                cur = set(range(1,root+1))
                for j in range(5):
                    via_products = {r*prod(f) for f in product((1,*P),repeat=j)
                                    for r in range(1,root+1)}
                    assert cur == via_products
                    assert len(cur) <= root * (1+len(P))**j
                    assert max(cur) <= root * max((1,*P))**j
                    for q in cur:
                        ds = divisors(q)
                        assert ds <= cur
                        closures += len(ds)
                    examples += 1
                    visits += len(cur)
                    largest = max(largest,(len(cur),max(cur)))
                    cur = cur | {q*p for p in P for q in cur}
    return dict(examples=examples, tested_moduli=visits, divisor_tests=closures,
                largest_by_size=list(largest))


def multiples():
    cases = inputs = 0
    for N in range(4,2049,2):
        X = isqrt(N)
        for m in range(2,min(X,30)+1):
            if gcd(m,N)>1:
                continue
            via_divisors = set().union(*(divisors(m*r) for r in range(1,X+1)))
            via_factors = {d*r for d in divisors(m) for r in range(1,X+1)}
            assert via_divisors == via_factors
            assert all(q//gcd(q,m) <= X for q in via_divisors)
            assert len(via_divisors) <= X*len(divisors(m))
            # Count all hits among complete periods of invertible residues.
            phi = sum(gcd(r,m)==1 for r in range(m))
            assert phi >= 1
            assert sum((N-r)%m==0 for r in range(m) if gcd(r,m)==1) == 1
            for n in range(2,N//2+1):
                if (N-n)%m==0:
                    assert N-n > m and (N-n)//m >= 2
                    inputs += 1
            cases += 1
    return dict(examples=cases, composite_complements=inputs)


def scaling():
    cases = 0
    for exponent in (1,2,3,5):
        # L is chosen to make each power rational. These are algebraic
        # parameter checks, not claims about an asymptotic cutoff.
        for b in range(2,10):
            L = b**(4*exponent)
            gain = F(b)
            root = F(b**8)
            rho = gain/L
            before = root*L**2*gain
            after = rho*before
            assert 0<rho<=1
            assert after == root*L*gain**2
            assert after*L == root*L**2*gain**2
            assert (21*after <= root*L*b**4) == (b*b >= 21)
            for u in range(1,10):
                for v in range(1,6):
                    for s in range(1,6):
                        G = F(1+u**3,s)
                        mass = G*L/(16384*v)
                        assert 32768*v*(rho*mass/2)==gain*G
                        assert 0<=rho*F(v,5)<=1
                        cases += 1
    return cases


def run():
    if not __debug__:
        raise SystemExit('Use Python without -O.')
    data = dict(conductors=conductors(), multiples=multiples(), scaling=scaling())
    path = Path(__file__).with_name('exponents-checks.json')
    if '--write' in sys.argv:
        path.write_text(json.dumps(data,indent=2)+'\n')
    assert json.loads(path.read_text()) == data
    print('Restricted conductor checks',data,flush=True)
    if '--write' not in sys.argv:
        audit_threshold.run()


if __name__ == '__main__':
    run()
