"""Small finite checks of the square-difference and fixed-point arguments.

Use 2-by-2 tables, one square neighbour on each axis and one valid
displacement pair per test. These toy thresholds do not test U4.
"""
from itertools import combinations, product
import json
from math import isqrt

X = (7, 43, 79)
Y = (101, 137, 173, 317)
R = frozenset(product(X, Y))
GRIDS = [frozenset(product(a, b)) for a in combinations(X, 2) for b in combinations(Y, 2)]


def subsets(items):
    items = sorted(items)
    for n in range(len(items)+1):
        yield from map(frozenset, combinations(items, n))


def mul(t):
    return t[0]*t[1]


def prime(n):
    return n > 1 and all(n % i for i in range(2, isqrt(n)+1))


def panel(cols):
    return frozenset(product(X, cols)) - {(79, cols[-1])}


PANELS = {h: panel(cols) for offsets, cols in [((6270, 38610), Y[:3]), ((5370, 25040), Y[1:])]
          for h in offsets}
D = frozenset(mul(t)+h for h, cells in PANELS.items() for t in cells)


def square(d):
    return d > 0 and isqrt(d)**2 == d


def linked(t, cells, directed):
    return all(any(z[1-i] == t[1-i] and
                   square(z[i]-t[i] if directed else abs(z[i]-t[i])) for z in cells)
               for i in (0, 1))


def step(cells):
    return frozenset(t for t in cells if linked(t, cells, False) and
                     any(t in b and b <= cells for b in GRIDS))


def iterate(f, cells):
    trace = [cells]
    while True:
        nxt = f(cells)
        if nxt == cells:
            return trace
        assert nxt < cells
        trace.append(nxt)
        cells = nxt


def supports(p, q):
    # Enumerate every possible displacement from its starting and ending points.
    moves = {d-mul(t) for d in D for t in R}
    out = {}
    for u, v in product(sorted(moves), repeat=2):
        if u % p or v % q or v == u:
            continue
        both = frozenset(t for t in R if mul(t)+u in D and mul(t)+v in D)
        inside = frozenset(t for t in both if linked(t, both, True))
        if any(g <= inside for g in GRIDS):
            out[u, v] = inside
    return out


def largest(allowed):
    return frozenset().union(*(s for s in subsets(allowed) if step(s) == s))


def run():
    assert len(D) == 32 and len(set(map(mul, R))) == 12
    assert all(map(prime, D | set(X) | set(Y)))
    tests = [(11, 11), (4, 2)]
    groups = [supports(*pq) for pq in tests]
    assert [list(g) for g in groups] == [[(6270, 38610), (38610, 6270)], [(25040, 5370)]]
    options = {}
    for cells in subsets(R):
        active = []
        for g in groups:
            union = set()
            for inside in g.values():
                ok = iterate(step, cells & inside)[-1]
                assert ok == largest(cells & inside)
                union.update(ok)
            active.append(union)
        options[cells] = active

    def prune(cells, weights):
        # Integer numerators of weights over 2. Drop at total failed weight >= 1.
        return frozenset(x for x in cells if sum(w for w, good in zip(weights, options[cells])
                                                 if x not in good) < 2)

    traces = {}
    for weights in product(range(4), repeat=2):
        trace = iterate(lambda cells: prune(cells, weights), R)
        exact = frozenset().union(*(s for s in options if prune(s, weights) == s))
        assert exact == trace[-1]
        traces[weights] = [len(s) for s in trace]
    assert traces[2, 2] == [12, 2, 0] and traces[1, 1] == [12, 6]
    assert traces[2, 0] == traces[0, 2] == [12, 4]

    # Check the independent-set charge for arbitrary orders on a short interval.
    # Each vertex is removed with all its remaining square neighbours.
    from itertools import permutations
    orders = 0
    for order in permutations(range(7)):
        k = 1 + max(sum(square(abs(y-x)) for y in order[i+1:]) for i, x in enumerate(order))
        chosen = []
        for x in order:
            if not any(square(abs(y-x)) for y in chosen):
                chosen.append(x)
        assert all(not square(abs(x-y)) for x, y in combinations(chosen, 2))
        assert k * len(chosen) >= len(order)
        orders += 1
    return dict(rows=X, columns=Y, prime_targets=sorted(D), modulus_pairs=tests,
                shift_pairs=[list(g) for g in groups], unit_each=traces[2, 2],
                half_each=traces[1, 1], first_only=traces[2, 0], second_only=traces[0, 2],
                fixed_point_subsets=len(options), weight_vectors=len(traces),
                deletion_orders=orders, toy_parameters=dict(table=[2, 2], neighbours=1,
                required_pairs=1), u4_instance=False)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O.')
    print(json.dumps(run(), sort_keys=True, indent=2))
