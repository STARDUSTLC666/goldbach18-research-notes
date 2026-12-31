"""Exhaustive integer tests for the v21 product sieve and two-column rule.

Run with Python 3.11 or later. All group sizes here are small examples,
not witnesses to the hypotheses imposed on a Goldbach swap.
"""
import argparse
from itertools import combinations, product
from math import prod
from pathlib import Path
import json


def local_moments():
    # Scale all local terms by p. This keeps all identities integral.
    ps = (2, 3, 5)
    period = prod(ps)
    divisors = sorted((prod(J), J) for i in range(len(ps)+1) for J in combinations(ps, i))
    tables = cross = moments = half = passed = 0
    example = {}
    for masks in product(*(range(1 << p) for p in ps)):
        tables += 1
        a = {p: mask.bit_count() for p, mask in zip(ps, masks)}
        blocked = {p: {r for r in range(p) if mask >> r & 1} for p, mask in zip(ps, masks)}
        good = [n for n in range(period) if all(n % p not in blocked[p] for p in ps)]
        dens = prod(p-a[p] for p in ps)
        assert len(good) == dens
        ws, terms = [], []
        for d, J in divisors:
            ws.append(prod(a[p] if p in J else p-a[p] for p in ps))
            u = [prod((a[p]-p*(n % p in blocked[p])) if p in J else (p-a[p])
                      for p in ps) for n in range(period)]
            assert all(u[n] == u[n % d] for n in range(period))
            assert all(u[n] == ws[-1] for n in good)
            terms.append(u)
        assert sum(ws) == period
        for i, u in enumerate(terms):
            for j, v in enumerate(terms):
                assert sum(x*y for x,y in zip(u,v)) == (period*dens*ws[i] if i == j else 0)
                cross += 1
        # 2*sum(log(p)*a_p/p) <= log z, checked by clearing all denominators.
        threshold = prod(p**(2*a[p]*(period//p)) for p in ps)
        lhs, share = [0]*period, 0
        for (z, _), u, w in zip(divisors, terms, ws):
            lhs = [x+y for x,y in zip(lhs, u)]
            share += w
            if threshold <= z**period:
                assert 2*share >= period
                half += 1
            assert all(lhs[n] == share for n in good)
            assert sum(x*x for x in lhs) == period*dens*share
            assert sum(x**4 for x in lhs) <= period**4 * prod(p+15*a[p] for p in ps)
            passed += len(good)
            moments += 1
            if masks == (1, 1, 3) and z == 15:
                example = dict(denominator=period, forbidden=[[0], [0], [0,1]], z=z,
                               survivors=good, density_numerator=dens,
                               share_numerator=share, square_numerator=dens*share,
                               square_denominator=period**2)
    return dict(tables=tables, ordered_cross_products=cross, truncations=moments,
                certified_half=half, survivor_values=passed, example=example)


def assign():
    # Exhaust the populations 0,1,2 in each nonzero class on both sides.
    cases = valid = mixed = 0
    for p in (3, 5, 7):
        rows = list(product(range(3), repeat=p-1))
        for x in rows:
            for y in rows:
                cases += 1
                cheap = [r for r in range(p-1) if min(x[r], y[r]) <= 1]
                for k in range(1, len(cheap)+1):
                    # Demand is k in this finite test. Select exactly k scarce classes.
                    left = [r for r in cheap[:k] if x[r] <= y[r]]
                    right = [r for r in cheap[:k] if x[r] > y[r]]
                    charge = sum(x[r] for r in left) + sum(y[r] for r in right)
                    assert charge == sum(min(x[r],y[r]) for r in cheap[:k])
                    assert charge <= k
                    assert (p-1-k)*p**k <= (p-1)**(k+1)
                    valid += 1
                    if sum(a <= 1 for a in x) < k and sum(a <= 1 for a in y) < k:
                        mixed += 1
    assert mixed > 0
    return dict(pairs=cases, choices=valid, only_joint=mixed)


def persistence():
    # Same two columns as in the previous four-step example. A row passes
    # if both nonzero residues mod 3 occur on both sides within that row.
    x = [211, 191, 197, 37, 157, 353, 193, 179]
    y = [2101, 1661, 407, 1507, 1837, 143, 1243, 1649]
    values = x+y
    mask = lambda f: sum(1 << j for j,n in enumerate(values) if f(j,n))
    tests = []
    for n in values:
        tests.append([mask(lambda j,v: (j//8 == side and v%p == n%p and v%3 == u))
                       for p in (5,7) for u in (1,2) for side in (0,1)])
    def step(s):
        return sum(1 << j for j in range(16) if (s>>j)&1 and all(s&m for m in tests[j]))

    ps = (3, 5, 7, 11)
    # All nonzero classes with zero population, represented by bit masks.
    missing = {}
    for side in (0,1):
        for p in ps:
            for s in range(256):
                seen = {values[j+8*side] % p for j in range(8) if s>>j & 1}
                missing[side,p,s] = sum(1 << r for r in range(1,p) if r not in seen)
    count = strict = accepted = 0
    for s in range(1 << 16):
        states = [s]
        while (t := step(states[-1])) != states[-1]:
            assert t & ~states[-1] == 0
            states.append(t)
        end = states[-1]
        for p in ps:
            exc = missing[0,p,end&255] | missing[1,p,end>>8]
            across = 0
            for i in states:
                for j in states:
                    e = missing[0,p,i&255] | missing[1,p,j>>8]
                    assert not (e & ~exc)
                    across |= e
                    count += 1
            assert across == exc
            accepted += (exc.bit_count() < 2)
            start = missing[0,p,s&255] | missing[1,p,s>>8]
            strict += (start.bit_count() < 2 <= exc.bit_count())
    trace = [[(s&255).bit_count(), (s>>8).bit_count()] for s in states]
    assert trace == [[i,i] for i in range(8,3,-1)]
    assert strict and accepted
    return dict(initial_pairs=1<<16, paired_round_checks=count,
                good_for_all_rounds=accepted, initially_good_then_lost=strict, trace=trace)


def main():
    if not __debug__:
        raise RuntimeError('Run without -O so all assertions execute.')
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true',help='Write the reference JSON to this directory.')
    a = ap.parse_args()
    report = dict(product_sieve=local_moments(), two_sides=assign(), same_set=persistence())
    path = Path(__file__).with_name('products-checks.json')
    data = json.dumps(report,ensure_ascii=False,indent=2)+'\n'
    if a.write:
        path.write_text(data,encoding='utf-8')
    else:
        assert report == json.loads(path.read_text(encoding='utf-8'))
    print(data,end='')


if __name__ == '__main__':
    main()
