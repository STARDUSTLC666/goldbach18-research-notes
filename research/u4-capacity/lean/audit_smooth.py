"""Finite exact checks for U4. No zero computations or asymptotic cutoffs."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, lcm
from pathlib import Path
import json
import sys

import audit_exponents


@lru_cache(None)
def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


@lru_cache(None)
def phi(n):
    return sum(gcd(n, t) == 1 for t in range(n))


def subsets(s):
    return [tuple(c) for j in range(len(s)+1) for c in combinations(s, j)]


def tables():
    cases = pairs = disjoint = overlaps = 0
    for L in (2, 3, 5, 7, 11, 17):
        primes = [p for p in range(L+1, 32*L+1) if prime(p)][:5]
        for P in subsets(primes):
            for Q in subsets(primes):
                j = sum(F(1, phi(lcm(p, q))) for p in P for q in Q)
                common = set(P) & set(Q)
                a = sum(F(1, phi(p)) for p in P)
                b = sum(F(1, phi(q)) for q in Q)
                assert j == a*b + sum(F(phi(p)-1, phi(p)**2) for p in common)
                assert L**2*j <= 4*len(P)*len(Q) + 2*L*len(common)
                cases += 1
                pairs += len(P)*len(Q)
                if common:
                    overlaps += 1
                else:
                    disjoint += 1
    return dict(cases=cases, ordered_pairs=pairs, disjoint=disjoint, overlapping=overlaps)


def composite_rows():
    P = (2, 3, 4, 5, 6, 8, 9, 10, 12, 15)
    Q = (1, 3, 4, 5, 6, 7, 9, 12)
    cases = incidences = noncoprime = 0
    for N in range(12, 160, 2):
        for k in range(7):
            u = {p: F((p + k) % 6, 5) for p in P}
            v = {q: F((2*q + k) % 9, 4) for q in Q}
            # Exercise the finite covering step without assuming a prime distribution.
            A = [a for a in range(2, N) if not prime(a) and
                 sum(v[q] for q in Q if (N-a) % q == 0) >= 1]
            V = [a for a in A if (a+N+k) % 5]
            B = max((phi(lcm(p,q))*sum((N-a) % lcm(p,q)==0 for a in V)
                     for p in P for q in Q), default=0)
            score = sum(u[p] for a in V for p in P if (N-a) % p == 0)
            J = S = F(0)
            for p in P:
                for q in Q:
                    d = lcm(p, q)
                    J += u[p]*v[q]/phi(d)
                    n = sum((N-a) % p == 0 and (N-a) % q == 0 for a in V)
                    assert n == sum((N-a) % d == 0 for a in V)
                    S += u[p]*v[q]*n
                    incidences += n
                    noncoprime += gcd(p,q) > 1
            assert score <= S <= J*B
            cases += 1
    return dict(cases=cases, composite_or_prime_pairs=cases*len(P)*len(Q),
                common_factor_pairs=noncoprime, double_hits=incidences)


def directed():
    cases = rows = checked = looped = primes = multi = empty = 0
    for N in range(14, 322, 2):
        O = {p for p in range(2, N) if prime(p)}
        # Use actual sets of primes and composites. All endpoints of prime
        # representations are deleted. V may be any subset of the additions.
        paired = {d for d in O if N-d in O}
        stock = [a for a in range(2, N//2) if a not in O and N-a not in O]
        for k in range(6):
            D = paired | {d for d in O if (d+2*k) % 7 < 3}
            if len(stock) < len(D):
                continue
            A = set((stock[k:] + stock[:k])[:len(D)])
            # Also include additions with prime complement when D permits this.
            for a in range(2, N//2):
                if a not in O and N-a in D and (a+k) % 5 == 0 and A:
                    A.remove(max(A))
                    A.add(a)
            assert len(D) == len(A) and not A & O
            S = O-D | A
            assert all(N-a not in S for a in S)
            active = {d for d in D if N-d in O or N-d in A}
            free = D-active
            V = {a for a in A if (a+k) % 4}
            P = [p for p in (2,3,4,5,7,9,11,13,17) if (p+k) % 6]
            # The graph counting lemma permits arbitrary divisors, so add a
            # larger prime row to exercise the exceptional singleton case.
            large = [N-a for a in V if prime(N-a)]
            if large and max(large) not in P:
                P.append(max(large))
            R = {p: [r for r in P if (r*p+3*r+N+k) % (3+k) < 2] for p in P}
            excess = {d for d in free if not any((N-d)%p == 0 for p in P)}
            err = extra = both = 0
            cost = F(0)
            B = 0
            for p in P:
                E = [a for a in V if (N-a)%p == 0]
                err += abs(len(E) - sum((N-d)%p == 0 for d in D))
                miss = {a for a in A if (N-a)%p == 0 and not prime(N-a)
                        and not any((N-a)%r == 0 for r in R[p])}
                cnt = sum((N-a)%r == 0 for a in E for r in R[p])
                assert len(E) <= len(miss) + 1 + cnt
                assert sum(prime(N-a) for a in E) <= 1
                extra += len(miss)
                both += cnt
                for r in R[p]:
                    d = lcm(p,r)
                    B = max(B, phi(d)*sum((N-a)%d == 0 for a in V))
                    cost += F(1, phi(d))
                primes += sum(prime(N-a) for a in E)
                rows += 1
                checked += len(E)
                multi += sum(sum((N-a)%r == 0 for r in R[p]) > 1 for a in E)
                looped += p in R[p]
                empty += not R[p]
            assert both <= cost*B
            assert len(D) <= len(active)+len(excess)+err+len(P)+extra+both
            cases += 1
    assert min(primes, multi, looped, empty) > 0
    return dict(cases=cases, rows=rows, entries=checked, prime_complements=primes,
                multiple_matches=multi, loops=looped, empty_neighbors=empty)


def smoothing():
    moment = tail = endpoint = 0
    for j in range(12):
        w = F(j, 11)
        for i in range(-9, 10):
            v = F(i, 9)
            assert (1-w)*(-w*v)+w*((1-w)*v) == 0
            assert (1-w)*(-w*v)**2+w*((1-w)*v)**2 == w*(1-w)*v*v <= w
            moment += 1
    for k in range(1, 13):
        for i in range(141):
            t = F(i, 10)
            for root in (1, 2, 4, 16, 81, 729):
                height = 1 if t**k <= root else root
                assert (int(t)+1)**4*height <= 16*(1+t**(4+k))
                tail += 1
    for K in (1, 2, 8, 101):
        for h in range(1, 21):
            for root in range(1, 25):
                E = h*(2048+K*K)*root
                rho = F(1, 200*(2048+K*K)*h)
                assert 0 < rho <= 1 and 21*rho*2*E <= root and rho*2*E == F(root, 100)
                endpoint += 1
    return dict(variance=moment, decay=tail, endpoint=endpoint)


def run():
    if not __debug__:
        raise SystemExit('Use Python without -O.')
    data = dict(tables=tables(), fractions=composite_rows(), links=directed(), bounds=smoothing())
    path = Path(__file__).with_name('smooth-checks.json')
    if '--write' in sys.argv:
        path.write_text(json.dumps(data, indent=2)+'\n')
    assert json.loads(path.read_text()) == data
    print('Smoothing and joint covers', data, flush=True)
    if '--write' not in sys.argv:
        audit_exponents.run()


if __name__ == '__main__':
    run()
