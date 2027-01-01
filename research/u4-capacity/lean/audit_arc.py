"""Finite checks of odd-character moments and arc localization, independent of Lean."""

import cmath
from collections import Counter
from functools import lru_cache
from itertools import combinations
import json
import math
from pathlib import Path

from audit_trace import characters, weights

PRIMES = {i for i, bit in enumerate(weights(128)[0]) if bit}


def close(a, b):
    assert abs(a-b) < 2e-7 * (1+abs(b)), (a, b)


def le(a, b):
    assert a <= b + 2e-7 * (1+abs(b)), (a, b)


@lru_cache(None)
def spectrum(q):
    units = sorted(x for x in range(1, q) if math.gcd(x, q) == 1)
    roots = [cmath.exp(2j*math.pi*k/len(units)) for k in range(len(units))]
    rows = []
    for c in characters(q, units):
        r = [0j]*q
        for x, j in zip(units, c):
            r[x] = roots[j]
        rows.append(r)
    assert len(rows) == len(units)
    return rows


def kernel(h, u):
    return sum(u**i for i in range(h))


def check(n, D, A, stats, example=False):
    P = PRIMES & set(range(2, n))
    S = (P-D) | A
    assert D <= P and A <= set(range(2, n))-P and len(A) == len(D)
    assert not any(n-x in S for x in S)
    good = all(abs(sum(r[x % q] for x in A)-sum(r[x % q] for x in D)) <= math.sqrt(n)+1e-9
               for q in range(2, math.isqrt(n)+1) for r in spectrum(q))
    stats['pair_free'] += 1
    stats['passes_C_zero'] += int(good)
    if example:
        assert good
    Z = sorted(A | D)
    sign = {x:(1 if x in A else -1) for x in Z}
    out = []
    for q in range(3, n+1, 2):
        rows = spectrum(q)
        phi = len(rows)
        odd = [r for r in rows if r[-1].real < 0]
        assert 2*len(odd) == phi
        data = [(r[2], 2*abs(sum(sign[x]*r[x % q] for x in Z))**2) for r in odd]
        energy = sum(w for t,w in data)
        moments = []
        for j in range(9):
            m = 2**j
            direct = 0
            for x in Z:
                for y in Z:
                    if math.gcd(y, q) != 1:
                        continue
                    # Orthogonality with and without reflection.
                    for d in (1, -1):
                        if (m*x - d*y) % q:
                            continue
                        direct += d*phi*sign[x]*sign[y]
                        if j and y % 2:
                            b = y - d*m*x
                            assert b and abs(b) <= 2*m*n and b % q == 0
                            i,r = divmod(y, m)
                            assert b % m == r and i + (r-b)//m == d*x
                            stats['signed_row_checks'] += 1
            close(sum(t**j*w for t,w in data), direct)
            moments.append(direct)
            stats['dyadic_moments'] += 1
        for z in (1, 1j, -1, cmath.exp(0.37j)):
            ell = math.log(math.log(n))
            radius = ell/math.log(n)
            inside = [w for t,w in data if abs(t-z) <= radius]
            if example and q == 53:
                out.append({'center':[round(z.real,6), round(z.imag,6)], 'q':q,
                            'odd_count':len(odd), 'disk_count':len(inside),
                            'total_energy':round(energy,6), 'local_energy':round(sum(inside),6)})
            for h in range(1, 5):
                total = triple = 0.0
                for t,w in data:
                    u = z.conjugate()*t
                    a,b = kernel(h,u),kernel(2*h,u)
                    total += abs(a)**2*w
                    triple += (b.conjugate()*a*a).real*w
                    le(abs(a)*abs(u-1),2)
                # Expand the two kernels using the integer pair counts.
                def coeff(d):
                    return moments[abs(d)]*(z**(-d)).real
                matrix = sum(coeff(j-i) for i in range(h) for j in range(h))
                three = sum(coeff(i+j-k) for i in range(h) for j in range(h) for k in range(2*h))
                close(total,matrix)
                close(triple,three)
                B = max(map(abs,moments[1:2*h]))
                le(abs(total-h*energy),h*h*B)
                le(h*h*(energy-2*h*B),triple)
                if (h-1)*radius <= 0.5:
                    le(h*h*sum(inside),4*total)
                    stats['capture_checks'] += 1
                if h == 4:
                    mass = sum(w for t,w in data if abs(t-z) <= 1)
                    le(triple,2*h**3*mass+h*total/2)
                    le(energy,20*mass+25*B)
                    stats['inverse_checks'] += 1
                stats['kernel_pairs'] += 1
    return out


def main():
    stats = Counter()
    for n in range(4, 17, 2):
        P = PRIMES & set(range(2,n))
        for seq in combinations(range(2,n), len(P)):
            S = set(seq)
            stats['candidates'] += 1
            if not any(n-x in S for x in S):
                check(n,P-S,S-P,stats)
    extra = Counter()
    D,A = {5,19,23,31,61},{9,33,35,51,63}
    disks = check(128,D,A,extra,True)
    return {'exhaustive_even_4_through_16':dict(stats),
            'example':{'N':128,'D':sorted(D),'A':sorted(A),'stats':dict(extra),'disks':disks},
            'scope':'Finite character identities, offsets and kernel inequalities. No asymptotic claim.'}


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Use Python without -O.')
    result = main()
    record = Path(__file__).with_name('arc-checks.json')
    if record.exists():
        assert json.loads(record.read_text(encoding='utf8')) == result
    print(json.dumps(result,indent=2,sort_keys=True))
