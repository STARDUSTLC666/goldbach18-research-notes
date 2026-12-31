"""Independent finite checks for the simultaneous U4 bounds. No sample is used to infer an asymptotic estimate."""

import argparse
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
import json
from math import gcd, isqrt, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parent


@cache
def divisors(d):
    return tuple(j for j in range(1,d+1) if d % j == 0)


@cache
def mu(d):
    if d == 1:
        return 1
    return -sum(mu(j) for j in divisors(d) if j < d)


@cache
def phi(q):
    return sum(gcd(r,q) == 1 for r in range(q))


def powerset(s):
    for k in range(len(s)+1):
        yield from combinations(s,k)


@cache
def ln(x):
    return (Decimal(x.numerator)/Decimal(x.denominator)).ln()


def rounded(x):
    return format(x,'.8f')


def orthogonal_checks():
    pairs = intervals = maximal = signed = 0
    for b in range(1,8):
        for extra in (0,1,13,28):
            N = b**4+extra
            for kind in range(3):
                f = [[int(n % 35 == 1), (n*n+5*n+2) % 13-6, (2*n+1) % 7][kind]
                     for n in range(N)]
                signed += int(min(f)<0)
                raw, blocks, en = {}, {}, {}
                for q in range(1,b+1):
                    raw[q] = [q*sum(f[r::q]) for r in range(q)]
                    blocks[q] = [raw[q][r]-sum(blocks[d][r%d] for d in divisors(q) if d<q)
                                 for r in range(q)]
                    for r in range(q):
                        assert blocks[q][r] == sum(mu(q//d)*raw[d][r%d] for d in divisors(q))
                        assert raw[q][r] == sum(blocks[d][r%d] for d in divisors(q))
                    en[q] = Q(sum(z*z for z in blocks[q]),q)
                    assert en[q] == sum(x*blocks[q][n%q] for n,x in enumerate(f))
                for d in blocks:
                    for e in blocks:
                        z = [blocks[d][n%d]*blocks[e][n%e] for n in range(d*e)]
                        avg = en[d] if d == e else 0
                        assert sum(z) == avg*d*e
                        assert sum(z)*(N//(d*e))+sum(z[:N%(d*e)]) <= N*avg+b**3*(en[d]+en[e])
                        pairs += 1
                E = sum(en.values())
                F = sum(x*x for x in f)
                assert E <= 3*N*F
                together = [sum(w[n%d] for d,w in blocks.items()) for n in range(N)]
                sqs = [sum(w[n%d]**2 for d,w in blocks.items()) for n in range(N)]
                assert sum(x*x for x in together) <= (N+2*b**4)*E
                assert sum(sqs) <= 3*N*E
                for T in (1,2,3,4,6):
                    ratios = [max(abs(raw[d][n%d]) for d in raw if len(divisors(d))<=T)
                              for n in range(N)]
                    assert all(z*z <= T*y for z,y in zip(ratios,sqs,strict=True))
                    for t in (1, max(ratios)//2+1, max(ratios)+1):
                        bad = {i for i,x in enumerate(sqs) if t*t <= T*x}
                        assert len(bad)*t*t <= 9*T*N*N*F
                        assert all(i in bad or x<t for i,x in enumerate(ratios))
                        maximal += 1
                intervals += 1
    return dict(intervals=intervals,signed_inputs=signed,period_pairs=pairs,thresholds=maximal)


def avoidance():
    rows = pointwise = errors = 0
    for N in (102,128,210,256):
        for W in powerset((3,5,7,11)):
            for X in (1,3,10,32,128):
                factors = divisors(prod(W))
                a = []
                for n in range(N):
                    x = N-n
                    h = prod(p for p in W if x%p == 0)
                    cut = sum(mu(d) for d in factors if d<=X and n%d == N%d)
                    delta = int(h==1)-cut
                    assert gcd(prod(W),x) == h
                    assert delta == sum(mu(d) for d in divisors(h) if d>X)
                    assert abs(delta) <= (len(divisors(x)) if h>X else 0)
                    errors += int(delta!=0)
                    a.append(delta)
                    pointwise += 1
                for m in (1,2,3,6,10,25):
                    for r in range(m):
                        direct = sum(a[r::m])
                        baseline = sum(1 for n in range(r,N,m) if gcd(N-n,prod(W)) == 1)
                        expanded = sum(mu(d)*sum(1 for n in range(r,N,m) if (N-n)%d == 0)
                                       for d in factors if d<=X)
                        assert direct == baseline-expanded
                        rows += 1
    assert errors
    return dict(points=pointwise,truncations_with_error=errors,classes=rows)

def prime_table(n):
    t = bytearray([1])*(n+1)
    t[0:2] = b'\x00\x00'
    for p in range(2,isqrt(n)+1):
        if t[p]:
            t[p*p::p] = bytes((n-p*p)//p+1)
    return t


def adaptive(scores, count):
    best = max(sum(col)/count for col in scores)
    adaptive_score = sum(map(max, zip(*scores,strict=True)))/count
    assert best <= adaptive_score
    return best,adaptive_score


def swap():
    # At this small N, q and W are toy parameters used only for the algebraic checks.
    N = 128
    table = prime_table(N)
    P = {p for p in range(2,N) if table[p]}
    D,A = {5,19,23,31,61},{9,33,35,51,63}
    S = sorted(D|A)
    final = (P-D)|A
    assert D<=P and len(D)==len(A) and not P&A
    assert all(2<=a<N for a in A)
    assert not any(N-n in final for n in final)
    assert len(S)**2 <= N
    moduli = (1,3,5,7,8,9,11)
    raw, label, law = {},{},{}
    projections = 0
    for q in moduli:
        W = tuple(p for p in (3,5,7,11) if (N*q)%p)
        raw[q] = {n:(n%q,tuple(p for p in W if (N-n)%p == 0)) for n in S}
        label[q] = {n:(r if gcd(r,q)==1 else 1%q,h) for n,(r,h) in raw[q].items()}
        law[q] = {(r,h):prod(Q(1 if p in h else p-2,p-1) for p in W)/phi(q)
                  for r in range(q) if gcd(r,q)==1 for h in powerset(W)}
        assert sum(law[q].values()) == 1
        projections += sum(raw[q][n]!=label[q][n] for n in S)
    cases = wins = observed = 0
    for U in powerset(S):
        if not U:
            continue
        scores = []
        for q in moduli:
            c = Counter(label[q][n] for n in U)
            unprojected = Counter(raw[q][n] for n in U)
            off = sum(gcd(q,n)>1 for n in U)
            assert set(c)<=set(law[q])
            assert all(c[v]<=unprojected[v]+off for v in c)
            scores.append([ln(Q(c[label[q][n]],len(U))/law[q][label[q][n]]) for n in U])
            observed += len(U)
        best,gain = adaptive(scores,len(U))
        wins += int(gain-best>Decimal('1e-40'))
        cases += 1
    assert cases == 1023 and wins>0 and projections>0
    return dict(N=N,subsets=cases,moduli=len(moduli),observations=observed,
                nonunit_projections=projections,strict_improvements=wins)


def separating_sample():
    # A prime sample for comparing the statistics. No admissible swap is asserted.
    L = Decimal(128)*Decimal(2).ln()
    ell = L.ln()
    threshold = ell-ell.ln()
    X = 2**8
    assert (L/(576*ell)).exp() < 2
    assert all(len(divisors(q))<=L**16 for q in range(1,X+1))
    table = prime_table(500000)
    U = [n for n in range(257,500001) if table[n] and (n%137==1 or n%139==1)]
    assert len(U)==608
    scores = []
    for q in range(1,X+1):
        c = Counter(n%q for n in U)
        assert all(gcd(r,q)==1 for r in c)
        scores.append([ln(Q(c[n%q]*phi(q),len(U))) for n in U])
    fixed,adaptive_score = adaptive(scores,len(U))
    argmax = 1+max(range(X),key=lambda i:sum(scores[i]))
    selected = sum(max(a,b) for a,b in zip(scores[136],scores[138],strict=True))/len(U)
    assert argmax==137 and fixed<threshold<selected and selected==adaptive_score
    return dict(N='2^128',X=X,labels='empty prime set',sample_primes=len(U),
                best_fixed_modulus=argmax,fixed_score=rounded(fixed),
                adaptive_score=rounded(adaptive_score),threshold=rounded(threshold))


def main():
    if not __debug__:
        raise RuntimeError('Enable Python assertions for this check.')
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true',help='Regenerate the finite check record.')
    args = ap.parse_args()
    with localcontext() as ctx:
        ctx.prec = 50
        result = dict(blocks=orthogonal_checks(),mobius=avoidance(),swap=swap(),
                      comparison=separating_sample())
    ref = ROOT/'choices-checks.json'
    if args.write:
        ref.write_text(json.dumps(result,sort_keys=True,indent=2)+'\n',encoding='utf8')
    assert json.loads(ref.read_text(encoding='utf8')) == result
    print('Finite checks OK.', json.dumps(result,sort_keys=True))


if __name__ == '__main__':
    main()
