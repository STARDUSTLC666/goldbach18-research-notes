"""Independent finite checks for the U4 moment argument. No asymptotic estimate is inferred from the samples."""

import argparse
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import combinations
import json
from math import prod
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def factor(n):
    out = {}
    i = 2
    while i*i <= n:
        while n % i == 0:
            out[i] = out.get(i,0)+1
            n //= i
        i += 1
    if n > 1:
        out[n] = 1
    return out


def phi(n):
    for p in factor(n):
        n = n//p*(p-1)
    return n


def tau(n):
    return prod(a+1 for a in factor(n).values())


def prime(n):
    return n >= 2 and factor(n) == {n:1}


def all_sets(xs):
    for j in range(len(xs)+1):
        yield from combinations(xs,j)


def check_prefix():
    # Use both endpoints of each floor interval and exact integer powers.
    primes = [p for p in range(2,400) if prime(p)]
    counts = dict(samples=0, empty=0, full=0, crossing=0, many_omitted=0, exact_floor=0)
    for X in (1,2,3,6,29,30,31,35,100,210,2310,1000003,10**8):
        for N in (X**32,(X+1)**32-1):
            assert X**32 <= N < (X+1)**32
            for support in all_sets(primes[:9]):
                prefix_case(N,X,support,counts)
            for k in (12,18,24,36,48,64,72):
                prefix_case(N,X,primes[:k],counts)
    assert all(counts.values())
    return counts


def prefix_case(N,X,support,counts):
    if prod(support) > N:
        return
    m,i = 1,0
    while i < len(support) and support[i]*m <= X:
        m *= support[i]
        i += 1
    j = len(support)-i
    assert m <= X and (not j or m*support[i] > X)
    assert all(p**j <= N for p in support[:i])
    # Integer equivalent of j log N / 32 <= j log m + log N.
    assert N**j <= (m**j*N)**32
    counts['samples'] += 1
    counts['empty'] += int(i == 0)
    counts['full'] += int(j == 0)
    counts['crossing'] += int(i > 0 and j > 0)
    counts['many_omitted'] += int(j > 32)
    counts['exact_floor'] += int(m == X and j > 0)


def check_euler():
    P = [2,3,5,7,11,13,17]
    cases = 0
    for k in range(9):
        f = {p:Q((p+k)%6, 1+k%4) for p in P}
        weights = {prod(T):prod((f[p] for p in T),start=Q(1)) for T in all_sets(P)}
        cost = sum(w/phi(m) for m,w in weights.items())
        assert cost == prod(1+f[p]/(p-1) for p in P)
        for S in all_sets(P):
            x = prod(p**(1+(p+k)%3) for p in S)
            X = prod(S)
            credit = sum(w for m,w in weights.items() if m <= X and x%m == 0)
            assert credit == prod(1+f[p] for p in S)
            cases += 1
    return cases


def check_squares():
    shared = 0
    for x in range(1,20001):
        fx = factor(x)
        d = prod(p**(a//2) for p,a in fx.items())
        u = prod(p for p,a in fx.items() if a%2)
        assert d*d*u == x and all(a == 1 for a in factor(u).values())
        assert tau(u) == 2**len(factor(u))
        assert tau(x) <= tau(d)**2 * tau(u)
        assert Q(1,phi(d*d)) <= Q(tau(d)**2,d*d)
        shared += int(any(p in factor(u) for p in factor(d)))
    assert shared > 0
    return {'inputs':20000,'noncoprime_square_root_and_quotient':shared}


def check_rows():
    # Artificial supports test the finite row step without requiring a swap.
    rows = 0
    for N in (73,128,180,333,512):
        S = [n for n in range(1,N) if (n*n+N)%17 < 11]
        for q in range(1,26):
            R = [x for x in S if (N-x)%q == 0]
            Qset = {N-(N-x)//q for x in R}
            assert len(Qset) == len(R) and all(0 <= u < N for u in Qset)
            for m in range(1,29):
                lhs = sum((N-u)%m == 0 for u in Qset)
                rhs = sum((N-x)%(q*m) == 0 for x in S)
                assert lhs == rhs and phi(q)*phi(m)*lhs <= phi(q*m)*rhs
                rows += 1
    return rows


def check_swap():
    N = 128
    D,A = {5,19,23,31,61},{9,33,35,51,63}
    P = {p for p in range(2,N) if prime(p)}
    assert len(D) == len(A) and D <= P and not A & P
    assert all(2 <= a < N for a in A)
    final = (P-D)|A
    assert not any(N-x in final for x in final)
    # The triangle inequality bounds every character test at C=0.
    assert (len(D)+len(A))**2 <= N
    assert {d for d in D if N-d not in P|A} == {5,23}
    with localcontext() as ctx:
        ctx.prec = 48
        num, largest = 0, Decimal(0)
        B = Decimal(4).ln()
        for U in all_sets(sorted(D|A)):
            if not U:
                continue
            gain = Decimal(0)
            for p in sorted(P):
                r = Decimal(sum((N-x)%p == 0 for x in U))/len(U)
                y = r*(p-1)
                z = min(B,y.ln()) if y > 1 else Decimal(0)
                v = r*z - (z.exp()-1)/(p-1)
                for w in (Decimal(0),B/2,B):
                    assert r*w-(w.exp()-1)/(p-1) <= v + Decimal('1e-44')
                gain += v
            largest = max(largest,gain)
            num += 1
        assert num == 1023
        return {'N':N,'subsets':num,'largest_score_rounded':str(round(largest,8)),
                'complements':sorted(N-x for x in D|A)}


def main():
    if not __debug__:
        raise RuntimeError('Enable Python assertions for this check.')
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true',help='Regenerate the local reference JSON.')
    args = ap.parse_args()
    data = {'prefix':check_prefix(), 'euler':check_euler(), 'squares':check_squares(),
            'rows':check_rows(), 'swap':check_swap()}
    ref = ROOT/'moments-checks.json'
    if args.write:
        ref.write_text(json.dumps(data,ensure_ascii=False,sort_keys=True,indent=2)+'\n',encoding='utf-8')
    assert json.loads(ref.read_text(encoding='utf-8')) == data
    print('Finite checks OK.',json.dumps(data,ensure_ascii=False,sort_keys=True))


if __name__ == '__main__':
    main()
