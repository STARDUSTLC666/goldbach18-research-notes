"""Independent finite arithmetic tests for list tuning and fractional divisor covers."""

from fractions import Fraction
from math import gcd, prod
from pathlib import Path
import json
import sys

import audit_fixed


def phi(m):
    return sum(gcd(x,m) == 1 for x in range(m))


def rotations():
    cases = surviving = units = nonunits = 0
    primes = (2,3,5,7,11,13,17,19,23)
    for z in (1,2,3,5):
        small = [p for p in primes if p <= z]
        for m in range(1,49):
            other = [p for p in primes if p <= z*z and m%p]
            T = prod(other)
            exponent = prod(p-1 for p in other)
            for a in (29,31,49,77):
                for u in range(1,17):
                    N = a + m*u
                    assert all(a%p for p in small) and N%2 == (1+m*u)%2
                    hits = good = 0
                    for x in range(m):
                        live = True
                        for p in small:
                            y = (pow(m,exponent,p)*a + T*((N-a)//m + m*(a//m)+x))%p
                            assert y == (a%p if m%p else (T*(u+x))%p)
                            live &= bool(y)
                        hits += live
                        if gcd(u+x,m) == 1:
                            assert live
                            good += 1
                    assert hits >= good == phi(m)
                    units += good
                    nonunits += gcd(u,m) != 1
                    surviving += hits
                    cases += 1
    return dict(cases=cases, quotient_not_coprime=nonunits, units=units, passes=surviving)


def tuning():
    boundaries = {2048*4**j+b for j in range(81) for b in (-1,0,1)}
    test = set(range(1,100001)) | boundaries
    for m in test:
        t = r = 0
        while 2048*4**(t+1) <= m:
            t += 1
        while 4*4**r < m:
            r += 1
        assert t <= r and m <= 8192*4**t and (t == 0 or 2048*4**t <= m)
    return len(test)


def weights():
    tests = capped = 0
    for N in range(30,92,2):
        for X in (1,5,12,20):
            rows = range(1,X+1)
            d = {n for n in range(2,N) if n%3 == 2}
            a = {N-n for n in d}
            v = {n for n in a if n%5}
            sizes = lambda s: {m:sum((N-n)%m == 0 for n in s) for m in rows}
            D, V = sizes(d), sizes(v)
            err = sum(abs(D[m]-V[m]) for m in rows)
            assert len(a-v) == abs(D[1]-V[1])
            envelope = max(phi(m)*V[m] for m in rows)
            for j in range(10):
                w = {m:Fraction((j*m*m+3*m+N)%7,6) for m in rows}
                cost = sum(w[m]/phi(m) for m in rows)
                score = lambda B: sum(w[m]*B[m] for m in rows)
                def mass(s):
                    credit = [sum(w[m] for m in rows if (N-n)%m == 0) for n in s]
                    assert sum(credit) == score(sizes(s))
                    return sum(min(1,x) for x in credit)
                md, ma = mass(d), mass(a)
                assert md <= score(D) <= score(V)+err
                assert ma <= mass(v)+len(a-v) <= score(V)+err
                assert max(md,ma) <= score(V)+err <= envelope*cost+err
                tests += 1
                capped += md < score(D)
    return dict(cases=tests, strict_cap=capped)


def run():
    if not __debug__:
        raise SystemExit('Use Python without -O.')
    data = dict(rotations=rotations(), tuning=tuning(), weights=weights())
    path = Path(__file__).with_name('threshold-checks.json')
    if '--write' in sys.argv:
        path.write_text(json.dumps(data,indent=2)+'\n')
    assert json.loads(path.read_text()) == data
    print('Divisor and list checks', data, flush=True)
    if '--write' not in sys.argv:
        audit_fixed.run()


if __name__ == '__main__':
    run()
