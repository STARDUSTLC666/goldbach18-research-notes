"""Exact checks with small manual parameters, separate from the asymptotic theorems."""
from fractions import Fraction as F
from math import gcd, prod
from pathlib import Path
import json
import sys
import audit_profile as old
import audit_sieve as sieve


def primes(bound):
    return [p for p in range(2, bound+1) if sieve.prime(p)]


def lift_check(N, z):
    Q = z*z
    small = primes(Q)
    rows = [p for p in primes(113) if p > Q]
    residues = steps = affine = periods = masked = 0
    for m in range(1, 17):
        other = [p for p in small if m % p]
        T = prod(other)
        # The representative of w modulo m*T suffices for all prime tests.
        w = pow(m, prod(p-1 for p in other), m*T)
        assert gcd(m, T) == 1
        def lift(n):
            return w*n + T*((N-n)//m + m*(n//m))
        for n in range(N % m, N, m):
            u = (N-n)//m
            v = lift(n)
            for l in small:
                if m % l == 0:
                    assert (v - T*u) % l == 0 and (v % l == 0) == (u % l == 0)
                    masked += 1
                else:
                    assert (v - n) % l == 0
                residues += 1
            for q in range(1, Q+1):
                if n + m*q <= N:
                    assert (lift(n+m*q) - v) % q == 0
                    periods += 1
        for p in rows:
            if p <= m:
                continue
            slope = p*(w*m + T*(m-1))
            for q in range(1, Q+1):
                assert gcd(slope, q) == 1
                steps += 1
            js = set()
            for r in range((N-1)//p+1):
                if (N-p*r) % m:
                    continue
                i,j = divmod(r, m)
                js.add(j)
                shift = w*p*j + T*((N-p*j)//m + m*(p*j//m))
                assert lift(p*r) == slope*i + shift
                affine += 1
            assert len(js) <= 1
    assert min(residues, masked, periods, steps, affine) > 0
    return dict(N=N, z=z, residues=residues, masked=masked, periods=periods, steps=steps, affine=affine)


def windows(N, z, vertices):
    small = primes(z)
    tests = hits = repeated = extra = multiple = 0
    for n in vertices:
        x = N-n
        part = old.profile(x, small)
        assert gcd(x, prod(small)**N) == part
        rough = []
        for m in old.divisors(x):
            u = x//m
            passes = all(u % p for p in small)
            assert passes == (m % part == 0)
            if passes:
                rough.append(m)
            if not passes and any(u % p == m % p == 0 for p in small):
                repeated += 1
        assert min(rough) == part
        for H in (1,2,3,4,5,9,15,32,71):
            for factor in (1,2,4,8):
                cut = min(96, H*factor)
                good = [m for m in rough if H <= m <= cut]
                if H <= part <= cut:
                    assert part in good
                tests += 1
                hits += bool(good)
                extra += bool(good) and part < H
                multiple += len(good) > 1
    return dict(N=N, z=z, vertices=len(vertices), tests=tests, hits=hits,
                repeated=repeated, extra=extra, multiple=multiple)


def dilation(N, Y):
    def P(x):
        return prod((F(p,p-1) for p in primes(x) if x % p == 0), start=F(1))
    ts = old.divisors(N)
    ms = [m for m in range(1,Y+1) if gcd(m, N) == 1]
    seen = set()
    for m in ms:
        assert P(m)/m == F(1, sum(gcd(j,m) == 1 for j in range(1,m+1)))
        for t in ts:
            x = m*t
            assert gcd(x,N) == t and x not in seen
            assert P(x) == P(m)*P(t)
            seen.add(x)
    assert len(seen) == len(ts)*len(ms)
    assert sum(P(m)/m for m in ms)*sum(F(1,t) for t in ts) <= sum(P(x)/x for x in seen)
    return dict(N=N, Y=Y, units=len(ms), pairs=len(seen))


def run():
    if not __debug__:
        raise SystemExit("Run without -O")
    sample = sieve.witness()
    zs = (2,3,4,5,7)
    lifts = [lift_check(n,z) for n in (128,210,1000,4096) for z in zs]
    cases = [windows(sample['N'],z,sample['D']+sample['A']) for z in zs]
    cases += [windows(210,z,range(1,210)) for z in zs]
    assert all(sum(v[k] for v in cases)>0 for k in ('extra','multiple','repeated'))
    pairs = [dilation(n,64) for n in (12,30,60,128,210)]
    data = dict(lifts=lifts, windows=cases, dilations=pairs)
    path = Path(__file__).with_name('slices-checks.json')
    if '--write' in sys.argv:
        path.write_text(json.dumps(data,indent=2)+'\n')
    assert json.loads(path.read_text()) == data
    for key, fields in [('lifts', ['residues','masked','periods','steps','affine']),
                        ('windows', ['tests','hits','repeated','extra','multiple']),
                        ('dilations',['pairs'])]:
        print('Checked', len(data[key]), key, {k:sum(x[k] for x in data[key]) for k in fields},flush=True)
    old.run()


if __name__ == '__main__':
    run()
