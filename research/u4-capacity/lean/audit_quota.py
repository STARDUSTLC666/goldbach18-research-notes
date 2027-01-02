"""Finite consistency checks for the formulas. No U4 instance is assumed."""
from array import array
from bisect import bisect_right
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import isqrt
import json


def primes_to(n):
    mask = bytearray(b'\x01') * (n + 1)
    mask[:2] = b'\0\0'
    for p in range(2, isqrt(n) + 1):
        if mask[p]:
            mask[p*p::p] = b'\0' * (1 + (n - p*p) // p)
    return array('I', (p for p, flag in enumerate(mask) if flag))


def prime_bounds():
    # Square N and C = 0 give integer T. The precision affects only the
    # cutoff and the displayed normalization. Prime counts use integers.
    ns = [10**k for k in (4, 6, 8, 10, 12)]
    with localcontext() as ctx:
        ctx.prec = 45
        limit = int(isqrt(ns[-1]) * Decimal(ns[-1]).ln()) + 2
        primes = primes_to(limit)
        result = []
        for n in ns:
            root = isqrt(n)
            ll = Decimal(n).ln()
            y = Decimal(root) / ll
            assert min(abs(t - t.to_integral_value()) for t in [y, 2*y]) > Decimal('1e-15')
            i, j, k = (bisect_right(primes, u) for u in (int(y), int(2*y), root))
            assert i <= j <= k and n // primes[i] <= limit
            room = lambda p: bisect_right(primes, n // p)
            old = i * (root + 1) + sum(map(room, primes[i:k]))
            # Count usable slots directly by excluding earlier tail primes.
            new = j * (root + 1) + sum(room(p) - a for a, p in enumerate(primes[j:k]))
            triangle = (k - j) * (k - j - 1) // 2
            stripe = sum(map(room, primes[i:j])) - (j - i) * (root + 1)
            assert old - new == triangle + stripe
            result.append(dict(N=n, old=old, revised=new, triangle=triangle,
                               stripe_net=stripe,
                               difference_over_J=format((old-new)*ll*ll/n, '.8f')))
    return result


def price(g, u):
    return F(1) if u == 0 else min(F(1), F(g, 2*u))


def charge_checks():
    count = equal = 0
    for g in range(1, 20):
        for u in range(51):
            assert u * price(g, u) <= F(g, 2)
            for v in range(51):
                e = max(0, u*v-g*g)
                rhs = price(g, u) + price(g, v) + F(e, 2*g*g)
                assert rhs >= 1
                count += 1
                equal += rhs == 1
    return dict(cases=count, equalities=equal)


def score_checks(n):
    # S is a small semiprime universe. D, g and b are synthetic test inputs.
    primes = list(primes_to(n-1))
    rows = [p for p in primes if p*p <= n]
    candidates = {p*q: p for p in rows for q in primes if p <= q and p*q < n}
    xs = sorted(candidates)
    deleted = set(primes[::2])
    pairs = [(2, 3, F(1, 4)), (5, 5, F(1, 3)), (3, 7, F(1, 7))]
    g = 3
    def fee(q, x):
        return price(g, q * sum((x-d) % q == 0 for d in deleted))
    def total(x):
        return sum(w * (fee(p, x)+fee(q, x)) for p, q, w in pairs)
    assert sum(map(total, deleted)) <= g * sum(w for _, _, w in pairs)
    out = []
    for cap in [1, 2]:
        admissible = []
        def visit(index, chosen, counts):
            if index == len(xs):
                admissible.append(tuple(chosen))
                return
            visit(index+1, chosen, counts)
            x = xs[index]
            p = candidates[x]
            if x+x != n and n-x not in chosen and counts[p] < cap:
                counts[p] += 1
                visit(index+1, chosen+[x], counts)
                counts[p] -= 1
        visit(0, [], Counter())
        for case in ['constant', 'residue']:
            f = {x: F(1) if case == 'constant' else max(F(0), 1-total(x)) for x in xs}
            optimum = max(sum((f[x] for x in v), F(0)) for v in admissible)
            by_row = sum(min(cap, sum(f[x] for x in xs if candidates[x] == p)) for p in rows)
            best = by_row
            for j in range(8):
                tau = {p: F((p*j) % 8, 8) for p in rows}
                z = {x: max(F(0), f[x] - tau[candidates[x]]) for x in xs}
                winners = [x for x in xs if x+x != n and (n-x not in z or
                           (z[x], -x) > (z[n-x], x-n))]
                # Independent formulation using unordered complementary pairs.
                groups = {}
                for x in xs:
                    if 2*x != n:
                        a = min(x, n-x)
                        groups[a] = max(groups.get(a, 0), z[x])
                assert len(winners) == len(groups)
                prize = sum(z[x] for x in winners)
                assert prize == sum(groups.values())
                best = min(best, cap * sum(tau.values()) + prize)
                assert optimum <= best <= sum(f.values()) <= len(xs)
            out.append(dict(N=n, rows=rows, cap=cap, test=case, candidates=len(xs),
                            admissible=len(admissible), total=str(sum(f.values())),
                            exact_maximum=str(optimum), best_of_eight=str(best)))
    return out


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O.')
    print(json.dumps(dict(prime_bounds_C0=prime_bounds(), reciprocal=charge_checks(),
                          scores=score_checks(50)+score_checks(60)), indent=2))
