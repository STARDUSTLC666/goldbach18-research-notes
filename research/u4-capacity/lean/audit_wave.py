"""Independent checks for sharp windows, Fourier multipliers, and column ranks."""

import cmath
from collections import Counter
from functools import lru_cache
from itertools import combinations
import json
import math
from pathlib import Path

from audit_trace import characters, weights


def close(x, y):
    assert abs(x-y) < 2e-7 * (1+abs(x)+abs(y)), (x, y)


@lru_cache(None)
def table(q):
    units = [x for x in range(1, q) if math.gcd(q, x) == 1]
    h = len(units)
    roots = [cmath.exp(2j*math.pi*t/h) for t in range(h)]
    phases = [dict(zip(units, c)) for c in characters(q, units) if 2*c[-1] == h]
    assert 2*len(phases) == h
    return h, roots, phases


def sector(t, k, h, width):
    """Closed arc centered at phase t with endpoints t +- width."""
    return min((k-t) % h, (t-k) % h) <= width


def column_sum(row, roots, q, X):
    return sum(roots[row[x % q]] for x in X if x % q in row)


def small(D, A, q, stats):
    h, roots, chars = table(q)
    da = [(c[2],column_sum(c, roots, q, D),column_sum(c, roots, q, A)) for c in chars]
    for X, Y, ix, iy in [(D,D,1,1),(A,A,2,2),(A,D,2,1),(D,A,1,2)]:
        w = [(r[0],2*(r[iy].conjugate()*r[ix]-len(X & Y))) for r in da]
        for j in range(5):
            direct = sum(((2**j*x-y)%q==0)-((2**j*x+y)%q==0)
                         for x in X for y in Y if math.gcd(y,q)==1)
            base = int((2**j-1)%q==0)-int((2**j+1)%q==0)
            close(sum(roots[(j*k)%h]*a for k,a in w), h*(direct-base*len(X&Y)))
            stats['signed_moments'] += 1
        for width in sorted({0,h//6,h//2}):
            g = [int(sector(0,t,h,width)) for t in range(h)]
            f = [sum(a for k,a in w if sector(t,k,h,width)) for t in range(h)]
            def ft(v):
                return [sum(roots[(k*t)%h]*x for t,x in enumerate(v)) for k in range(h)]
            ftf, ftg = ft(f),ft(g)
            close(sum(abs(x)**2 for x in ftf), h*sum(abs(x)**2 for x in f))
            for j in range(h):
                close(ftf[j],ftg[j]*sum(roots[(j*k)%h]*a for k,a in w))
                stats['fourier_coefficients'] += 1
            cutoff = max(1,h//4)
            m = (h+cutoff-1)//cutoff
            b = max(abs(sum(roots[(j*k)%h]*a for k,a in w))
                    for j in range(h) if min(j,h-j)<=cutoff)
            r = max(abs(f[(t-s)%h]-f[t]) for s in range(m) for t in range(h))
            assert sum(abs(x)**2 for x in f) <= h*(b*b+r*r)+1e-6
            stats['variance_checks'] += 1
    for width in sorted({0,h//6,h//2}):
        for t in range(h):
            rows = [(u,v) for k,u,v in da if sector(t,k,h,width)]
            ed = 2*sum(abs(u)**2 for u,v in rows)
            ea = 2*sum(abs(v)**2 for u,v in rows)
            cross = 2*sum(u.conjugate()*v for u,v in rows)
            e = 2*sum(abs(v-u)**2 for u,v in rows)
            close(e,ed+ea-2*cross.real)
            center = 2*len(D)*len(rows)
            joint = (ea-center)**2+(ed-center)**2+2*abs(cross)**2
            assert (e-2*center)**2 <= 4*joint+1e-6
            assert (ea-ed)**2 <= 2*joint+1e-6
            stats['polarization_checks'] += 1


def prime(p):
    return p>1 and all(p%k for k in range(2,math.isqrt(p)+1))


def reduction(h):
    p = h+1
    while not prime(p):
        p += h
    for z in range(2,p):
        if pow(z,h,p)==1 and all(pow(z,d,p)!=1 for d in range(1,h) if h%d==0):
            return p,z
    raise ValueError('no root of the specified order')


def rank_mod(rows, p):
    """Gaussian elimination on the reductions of cyclotomic integers."""
    pivots = {}
    for row in rows:
        for j,a in enumerate(row):
            if not a:
                continue
            if j not in pivots:
                inv = pow(a,-1,p)
                pivots[j] = [(inv*x)%p for x in row]
                break
            row[:] = [(x-a*y)%p for x,y in zip(row,pivots[j])]
    return len(pivots)


def example():
    n,q,H = 2048,997,4
    P = {x for x,b in enumerate(weights(n)[0]) if b}
    D = {p for p in P if p<=n//2 and n-p in P}
    candidates = [x for x in range(9,n//2,2) if x not in P and n-x not in P]
    A = set(candidates[::len(candidates)//len(D)][:len(D)])
    S = (P-D)|A
    assert len(A)==len(D) and not any(n-x in S for x in S)
    assert 2*len(A) <= math.sqrt(n)*math.log(n)
    ell = math.log(math.log(n))
    assert prime(q) and n/(2*ell) <= q <= n/ell
    U = D|A
    def clash(x,y):
        return ((x!=y and (x-y)%q==0) or (x+y)%q==0 or
                any((2**j*x+d*y)%q==0 for j in range(1,2*H+1) for d in (-1,1)))
    kept = sorted(x for x in U if math.gcd(x,q)==1 and not any(clash(x,y) for y in U))
    assert len(kept)>1
    h,roots,chars = table(q)
    assert h%6==0
    p,zeta = reduction(h)
    upper = len({min(x%q,(-x)%q) for x in U if x%q})
    out = []
    coeffs = [[1]*len(kept),
              [1 if x in A else -1 for x in kept],
              [complex(x%7-3,x%5-2) for x in kept]]
    sums = [[sum(a*roots[c[x%q]] for x,a in zip(kept,b)) for c in chars] for b in coeffs]
    for b,vals in zip(coeffs,sums):
        for j in range(2*H+1):
            m = 2*sum(roots[(j*c[2])%h]*abs(v)**2 for c,v in zip(chars,vals))
            close(m,h*sum(abs(a)**2 for a in b) if j==0 else 0)
    for t in range(h):
        idx = [i for i,c in enumerate(chars) if sector(t,c[2],h,h//6)]
        ratios = [2*sum(abs(vals[i])**2 for i in idx)/(h*sum(abs(a)**2 for a in b))
                  for b,vals in zip(coeffs,sums)]
        assert all(1/20-1e-9 <= r <= 8+1e-9 for r in ratios)
        if t not in (0,1, h//6,h//4,h//2):
            continue
        def rank(T):
            return rank_mod(([pow(zeta,chars[i][x%q],p) if x%q in chars[i] else 0
                              for x in sorted(T)] for i in idx),p)
        full,clean = rank(U),rank(kept)
        assert full == upper and clean == len(kept)
        out.append(dict(rotation=t,odd_rows=len(idx),rank_before=full,rank_after=clean,
                        energy_ratios=[round(r,7) for r in ratios]))
    return dict(N=n,q=q,C=1,D=sorted(D),A=sorted(A),radius=1,depth=H,retained=kept,
                primitive_root_mod_p=zeta,p=p,order=h,rotations_checked=h,
                signed_class_upper_bound=upper,rank_checks=out)


def main():
    stats = Counter()
    for n in range(4,17,2):
        P = {x for x,b in enumerate(weights(n)[0]) if b and x<n}
        for a in combinations(range(2,n),len(P)):
            stats['candidates'] += 1
            S = set(a)
            if any(n-x in S for x in S):
                continue
            stats['pair_free'] += 1
            for q in range(3,n+1,2):
                small(P-S,S-P,q,stats)
    return dict(exhaustive_even_4_through_16=dict(stats),example=example(),
                scope='Finite identities and rank checks. No inference about asymptotic constants.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Use Python without -O.')
    result = main()
    record = Path(__file__).with_name('wave-checks.json')
    if record.exists():
        assert json.loads(record.read_text(encoding='utf8')) == result
    print(json.dumps(result,indent=2,sort_keys=True))
