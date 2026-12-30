"""Exact checks for small manually chosen cutoffs and separate synthetic graphs."""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations
from math import factorial, gcd, prod
from pathlib import Path
import json
import sys
import audit_sieve as sieve
import audit_window as window


def divisors(n):
    return [k for k in range(1, n+1) if n % k == 0]


def mu(n):
    primes = [p for p in divisors(n) if sieve.prime(p)]
    return (-1)**len(primes) if prod(primes) == n else 0


def profile(n, primes):
    left = n
    for p in primes:
        while left % p == 0:
            left //= p
    return n // left


def test_value(r, m):
    return F((r*13 + m*7 + r*m) % 23 - 11, 11)


def example(data, y, q):
    n, D, A = data['N'], data['D'], data['A']
    primes = [p for p in range(2, y+1) if sieve.prime(p)]
    modulus = prod(primes)**n
    semi = [a for a in A if any(sieve.prime(u) and sieve.prime(a//u) for u in divisors(a))]
    labels, powers, tests = {}, 0, 0
    for t in range(n):
        x = n - t
        m = profile(x, primes)
        assert m == gcd(x, modulus)
        r = t % q
        labels[t] = r, m
        powers += any(m % (p*p) == 0 for p in primes)
        coef = {j: sum(mu(i)*test_value(r, j//i) for i in divisors(j)) for j in divisors(m)}
        assert sum(coef.values()) == test_value(r, m)
        for cap in (1, 4, 11, 32, 127):
            value = sum(coef[j] for j in range(1, cap+1)
                        if modulus % j == 0 and n % j == t % j)
            assert abs(value - test_value(r, m)) <= len(divisors(x))**2*(m > cap)
            tests += 1
    a, b = Counter(labels[d] for d in D), Counter(labels[t] for t in semi)
    deficiency = sum((a-b).values())
    events = [set(v for i, v in enumerate(a) if mask >> i & 1) for mask in range(1 << len(a))]
    assert max(sum(a[v] - b[v] for v in event) for event in events) == deficiency
    def errors(perm):
        return sum(t not in semi or labels[t] != labels[d] for d, t in zip(D, perm))
    best = min(permutations(A), key=errors)
    assert errors(best) == deficiency
    for d, t in zip(D, best):
        if t in semi and labels[d] == labels[t]:
            assert (t-d) % q == 0
            assert all(((n-d) % m == 0) == ((n-t) % m == 0)
                       for m in range(1, n+1) if profile(m, primes) == m)
    return dict(N=n, y=y, q=q, truncations=tests, repeated_powers=powers,
                permutations=factorial(len(A)), deficiency=deficiency, events=len(events))


def graph(n, width, variant):
    # These are combinatorial tests only. They do not represent prime swaps.
    rows = list(range(n - n//8))
    graph = [set() for _ in range(n)]
    for q in range(width):
        column = [(d + q) % n for d in range(n)]
        assert len(set(column)) == n
        for d, a in enumerate(column):
            # Variant 2 leaves one right vertex with exactly one neighbour.
            if (variant == 1 and q < width//8) or (variant == 2 and a == 0 and q != width-1):
                continue
            assert a not in graph[d]
            graph[d].add(a)
    if variant == 2:
        assert sum(0 in graph[d] for d in rows) == 1
    assert min(len(graph[d])*8 for d in rows) >= 7*width
    # Enumerate the left subsets. For each one, maximize the score over right
    # subsets exactly by including each positive contribution.
    best = (-1, None, None)
    for mask in range(1 << len(rows)):
        U = [d for d in rows if (mask >> d) & 1]
        degrees = Counter(a for d in U for a in graph[d])
        W = {a for a in degrees if 4*degrees[a] > width}
        score = 4*sum(degrees[a] for a in W) - width*(len(U)+len(W))
        if score > best[0]:
            best = score, U, W
    score, U, W = best
    if variant == 2:
        assert 0 not in W
    assert score >= n*width and 4*min(len(U), len(W)) >= n
    assert all(4*len(graph[d] & W) >= width for d in U)
    assert all(4*sum(a in graph[d] for d in U) >= width for a in W)
    return dict(n=n, width=width, variant=variant, left_subsets=1 << len(rows),
                retained=[len(U),len(W)], four_times_score=score)


def run():
    if not __debug__:
        raise SystemExit("Run without -O")
    sample = sieve.witness()
    swaps = [example(sample, y, q) for y in (1,2,3,5,7,11,13) for q in range(1,10)]
    graphs = [graph(n, width, v) for n in (8,10,12,14)
              for width in sorted({8,n-1,n}) if width >= 8 for v in range(3)]
    assert min(x['deficiency'] for x in swaps) < max(x['deficiency'] for x in swaps)
    data = dict(example=sample, manual_cutoffs=swaps, synthetic_graphs=graphs)
    path = Path(__file__).with_name('profile-checks.json')
    if '--write' in sys.argv:
        path.write_text(json.dumps(data, indent=2)+'\n')
    assert json.loads(path.read_text()) == data
    print('Manual labels', len(swaps), {k: sum(row[k] for row in swaps)
          for k in ('truncations', 'events', 'permutations')},flush=True)
    print('Synthetic graphs', len(graphs), 'left subsets', sum(g['left_subsets'] for g in graphs),flush=True)
    window.run()


if __name__ == '__main__':
    run()
