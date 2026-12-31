"""Exact finite tests of the U4 pattern argument with separate high-precision log checks."""

import argparse
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
import json
from math import gcd, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def subsets(xs):
    for k in range(len(xs)+1):
        yield from combinations(xs, k)


def prime(n):
    return n > 1 and all(n % t for t in range(2, n) if t*t <= n)


def units(q):
    return tuple(n for n in range(q) if gcd(q, n) == 1)


def hits(N, W, n):
    return tuple(p for p in W if (N-n) % p == 0)


def observe(N, q, W, n, project=False):
    r = n % q
    if project and gcd(r, q) != 1:
        r = 1 % q
    return r, hits(N, W, n)


def model(q, W):
    assert q >= 1 and all(p >= 3 and prime(p) and q % p for p in W)
    rs = units(q)
    pi = {h:prod(Q(1 if p in h else p-2, p-1) for p in W) for h in subsets(W)}
    mu = {(r,h):Q(pi[h], len(rs)) for r,h in product(rs, pi)}
    assert sum(pi.values()) == sum(mu.values()) == 1 and min(mu.values()) > 0
    return pi, mu


def check_lift():
    # Check the shifted residue formula at masked and unmasked primes.
    checks = kept = 0
    for N in (38, 64, 126, 250):
        for z in (2, 3, 5, 7):
            ps = [t for t in range(2, z*z+1) if prime(t)]
            for m in range(1, 26):
                T = prod(p for p in ps if m % p)
                phiT = prod(p-1 for p in ps if m % p)
                for a in range(1, N):
                    if any(a % p == 0 for p in ps if p <= z):
                        continue
                    U = a + m * ((N-a+m-1)//m + a % 7)
                    assert U >= N and (U-a) % m == 0
                    D = (U-a)//m
                    shifts = [x for x in range(m) if gcd(D+x, m) == 1]
                    assert len(shifts) == len(units(m))
                    for p in ps:
                        if p > z:
                            break
                        b = pow(m, phiT, p)*a + T*(D + m*(a//m))
                        for x in shifts:
                            v = (b + T*x) % p
                            assert v != 0
                            if m % p:
                                assert v == a % p
                                if N % p and (N-a) % p:
                                    assert v != N % p
                            else:
                                assert v == T*(D+x) % p
                            kept += 1
                    checks += 1
    return dict(lifts=checks, local_tests=kept)


def check_crt():
    num = residues = lists = 0
    for N in (2, 18, 70, 128, 330):
        for q in range(1, 20):
            for W in subsets([p for p in (3, 5, 7, 11) if (N*q) % p]):
                pi, mu = model(q, W)
                period = q * prod(W)
                c = Counter(observe(N,q,W,n) for n in range(period) if gcd(n,period) == 1)
                assert c.keys() == mu.keys()
                assert all(c[v] == m*c.total() for v,m in mu.items())
                for H in pi:
                    J = set(W)-set(H)
                    cross = prod(Q((p-1)**2, (p-1)**2-1) for p in J)
                    miss = prod(Q(p-2,p-1) for p in J)
                    assert cross <= 2 and cross*miss == prod(Q(p-1,p) for p in J)
                for k in range(5):
                    f = {H:set((prod(H)+j) % q for j in range(k)) for H in pi}
                    pr = sum(m for (r,h),m in mu.items() if r in f[h])
                    avg = sum(m*len(f[h].intersection(units(q))) for h,m in pi.items())
                    assert pr*len(units(q)) == avg <= k
                    lists += 1
                residues += c.total()
                num += 1
    return dict(laws=num, reduced_residues=residues, list_rules=lists)


def dec(x):
    return Decimal(x.numerator)/x.denominator


@cache
def ln(x):
    return dec(x).ln()


def kl(counts, mu):
    size = counts.total()
    assert set(counts) <= set(mu) and size > 0
    ratios = {v:Q(counts[v],size)/m for v,m in mu.items()}
    assert sum(m*ratios[v] for v,m in mu.items()) == 1
    a = sum(n*ln(ratios[v]) for v,n in counts.items() if n)/size
    b = sum(dec(Q(n,size))*(Decimal(n).ln()-Decimal(size).ln()-ln(mu[v]))
            for v,n in counts.items() if n)
    assert abs(a-b) < Decimal('1e-42') and a >= -Decimal('1e-42')
    return a

def check_correlation():
    # Arithmetic labels only. These samples make no claim to be a swap.
    N, q, W = 2**65536, 97, (3,5,7)
    pi, mu = model(q,W)
    period = q*prod(W)
    reps = {}
    for n in range(period):
        if gcd(n,period) == 1:
            reps[observe(N,q,W,n)] = n
    rs = units(q)
    order = [h for h,p in pi.items() for _ in range(int(len(rs)*p))]
    assert len(order) == len(rs)
    rule = dict(zip(rs,order,strict=True))
    dense = Counter({v:int(4608*m) for v,m in mu.items()})
    coupled = Counter({(r,rule[r]):48 for r in rs})
    together = dense+coupled
    scores = []
    for c in (dense,coupled,together):
        S = {reps[v]+period*j for v,k in c.items() for j in range(k)}
        assert len(S) == c.total() and 0 < min(S) <= max(S) < N
        counts = Counter(observe(N,q,W,n) for n in S)
        assert counts == c
        for r in rs:
            assert sum(cnt for (u,_),cnt in counts.items() if u == r)*len(rs) == len(S)
        for h,m in pi.items():
            assert sum(cnt for (_,v),cnt in counts.items() if v == h) == len(S)*m
        scores.append(kl(counts,mu))
    assert scores[0] == 0 and scores[1] > scores[2] > 0
    assert len(together) == len(mu)
    assert abs(scores[1]+sum(dec(m)*ln(m) for m in pi.values())) < Decimal('1e-42')
    prob = sum(m for (r,h),m in mu.items() if rule[r] == h)
    assert prob == sum(m*m for m in pi.values()) == Q(65,288)
    return dict(q=q,W=W,labels=len(mu),model_prediction=str(prob),
                kl_independent=str(round(scores[0],8)),kl_coupled=str(round(scores[1],8)),
                kl_full_support_mixture=str(round(scores[2],8)))


def check_swap():
    # Only check identities at this small N, without imposing the asymptotic cutoffs on q and W.
    N = 128
    P = {p for p in range(2,N) if prime(p)}
    D, A = {5,19,23,31,61}, {9,33,35,51,63}
    S, final = D|A, (P-D)|A
    assert len(D) == len(A) and D <= P and not A & P and all(2 <= a < N for a in A)
    assert not any(N-x in final for x in final)
    assert (len(D)+len(A))**2 <= N
    assert {d for d in D if N-d not in P|A} == {5,23}
    groups = trials = projected = 0
    probes = []
    for q in (1,3,5,13):
        W = tuple(p for p in (3,5,7,11) if q % p)
        _, mu = model(q,W)
        lab = {n:observe(N,q,W,n,True) for n in S}
        raw = {n:observe(N,q,W,n) for n in S}
        projected += sum(lab[n] != raw[n] for n in S)
        R = {n for n in S if lab[n] == raw[n] and n != 63}
        co = Counter(lab[n] for n in R)
        B = max(co[v]/mu[v] for v in mu)
        assert B >= len(R)
        weights = [dict.fromkeys(mu,1),{v:1+(v[0]+prod(v[1]))%11 for v in mu},
                   {v:Q(1, 1+v[0]+len(v[1])) for v in mu}]
        for w in weights:
            z = sum(mu[v]*w[v] for v in mu)
            for v in mu:
                w[v] = Q(w[v])/z
            assert sum(mu[v]*w[v] for v in mu) == 1
            assert sum(w[lab[n]] for n in R) <= B
            assert all(w[v] <= 64*N**3 for v in lab.values())
        w = weights[1]
        cap = max(w.values())
        probes.append(({n:w.get(raw[n],cap) for n in S}, B+len(S-R)*cap))
        for U in subsets(sorted(S)):
            if not U:
                continue
            c = Counter(lab[n] for n in U)
            best = kl(c,mu)
            lhs = len(U)*best
            rhs = len(U)*ln(B/len(U))+len(set(U)-R)*6*Decimal(N).ln()
            assert lhs <= rhs+Decimal('1e-42')
            for w in weights:
                score = sum(ln(w[lab[n]]) for n in U)
                assert score <= lhs+Decimal('1e-42')
                trials += 1
            groups += 1
    assert projected > 0 and groups == 4092
    mixed = 0
    for cs in product((Q(0),Q(1,2),Q(1)),repeat=len(probes)):
        f = {n:sum(a*v[n] for a,(v,_) in zip(cs,probes,strict=True)) for n in S}
        covered = {n for n in S if f[n] >= 1}
        assert len(covered) <= sum(f.values()) <= sum(a*b for a,(_,b) in zip(cs,probes,strict=True))
        mixed += 1
    return dict(N=N,subsets=1023,subset_modulus_pairs=groups,variational_tests=trials,
                nonunit_projections=projected,fractional_mixtures=mixed)


def main():
    if not __debug__:
        raise RuntimeError('Enable Python assertions for this check.')
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true',help='Regenerate the finite check record.')
    args = ap.parse_args()
    with localcontext() as ctx:
        ctx.prec = 50
        result = dict(lift=check_lift(),crt=check_crt(),correlation=check_correlation(),swap=check_swap())
    ref = ROOT/'patterns-checks.json'
    if args.write:
        ref.write_text(json.dumps(result,sort_keys=True,indent=2)+'\n',encoding='utf8')
    assert json.loads(ref.read_text(encoding='utf8')) == json.loads(json.dumps(result))
    print('Finite checks OK.', json.dumps(result,sort_keys=True))


if __name__ == '__main__':
    main()
