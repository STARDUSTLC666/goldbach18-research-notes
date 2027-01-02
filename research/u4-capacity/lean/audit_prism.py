"""Exact finite checks of the multiplier, the two energies and the modulus-35 example."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
import json
from math import gcd, isqrt, prod
from pathlib import Path

import audit_relay as relay


@cache
def divisors(t):
    return tuple(d for d in range(1, t+1) if t % d == 0)


@cache
def primes(t):
    return tuple(p for p in divisors(t) if len(divisors(p)) == 2)


@cache
def phi(t):
    return sum(gcd(t, j) == 1 for j in range(t))


@cache
def mu(t):
    return (-1)**len(primes(t)) if prod(primes(t)) == t else 0


def collisions(s, q):
    return sum(v*v for v in Counter(x % q for x in s).values())


def block(s, t):
    assert mu(t) and all(gcd(x, t) == 1 for x in s)
    m = sum(mu(t//d)*phi(d)*collisions(s, d) for d in divisors(t))
    b = Counter(x % t for x in s)
    # Independently multiply local character kernels on the full residue table.
    k = sum(i*j*prod((p-1)*((x-y) % p == 0)-1 for p in primes(t))
            for x, i in b.items() for y, j in b.items())
    assert m == k and m >= 0
    return m


def additive(s, q):
    # Ramanujan sums, including prime powers and q=1.
    return sum(mu(q//d)*d*collisions(s, d) for d in divisors(q))


def grid(limit):
    checked = 0
    for t in range(1, limit+1):
        if not mu(t):
            continue
        h = mass = F()
        for z in range(1, limit+1):
            h += F(1, z)
            if mu(z) and gcd(t, z) == 1:
                mass += F(1, phi(z))
            assert t*mass >= phi(t)*h
            checked += 1
    return dict(t_limit=limit, z_limit=limit, squarefree_t_and_z_bound_pairs=checked)


def level35(s, chi):
    bs = {t: block(s, t) for t in (1, 5, 7, 35)}
    assert sum(bs.values()) == phi(35)*collisions(s, 35)
    signed = sum(chi[x % 35] for x in s)
    assert bs[35] >= signed**2
    return dict(size=len(s), signed=signed, squares=bs, class_counts={
        q: [sum(x % q == r for x in s) for r in range(1, q)] for q in (5, 7)})


def shared_factors(chi):
    # Exhaust all moduli dividing a single period, in a finite model.
    # The largest discrepancy over all residue subsets is the sum of positive
    # deviations, since the total on the reduced classes is exactly the size.
    period = 5*7*11*13
    s = {x for x in range(period) if gcd(x, period) == 1 and chi[x % 35] == 1}
    scaled = {}
    for t in divisors(period):
        if t == 1:
            continue
        counts = Counter(x % t for x in s)
        scores = [phi(t)*counts[r]-len(s) for r in range(t) if gcd(t, r) == 1]
        assert sum(scores) == 0
        largest = F(sum(v for v in scores if v > 0), phi(t)*len(s))
        assert largest == (F(1, 2) if t % 35 == 0 else F(0))
        scaled[t] = str(largest)
    bad = [t for t in scaled if scaled[t] != '0']
    chosen = []
    for t in bad:
        if all(gcd(t, u) == 1 for u in chosen):
            chosen.append(t)
    excluded = sorted({p for t in chosen for p in primes(t)})
    assert bad == [35, 385, 455, 5005] and chosen == [35] and excluded == [5, 7]
    assert all(any(t % p == 0 for p in excluded) for t in bad)
    assert all(scaled[p] == '0' for p in primes(period))
    return dict(period=period, size=len(s), max_relative_error=scaled,
                exceptional_moduli=bad, maximal_coprime_family=chosen, excluded_primes=excluded)


def check_rows(a, rows):
    n = relay.N
    qmax = isqrt(isqrt(n))
    assert qmax == 20
    bands = {}
    for x, p, r in rows:
        if x in a:
            assert x == p*r and qmax < p <= r and p <= isqrt(n)
            bands.setdefault(p, set()).add(r)
    assert sum(map(len, bands.values())) == len(a)
    qa = range(1, qmax+1)
    total = sum(additive(a, q) for q in qa)
    weight = F()
    for p, w in bands.items():
        row = {p*x for x in w}
        assert all(additive(row, q) == additive(w, q) for q in qa)
        m = (n-1)//p+1
        assert max(w) < m
        en = sum(additive(w, q) for q in qa)
        assert en <= (m+qmax**2)*len(w)
        assert p*en <= 3*n*len(row)
        weight += F(1, p)
    assert total <= 3*n*len(a)*weight
    blocks = {t: block(a, t) for t in qa if mu(t)}
    for q in blocks:
        v = sum(F(t*blocks[t], phi(t)*phi(q//t)) for t in divisors(q))
        assert v == additive(a, q)
        assert sum(blocks[t] for t in divisors(q)) == phi(q)*collisions(a, q)
    cases = 0
    for r in qa:
        for z in range(1, qmax//r+1):
            h = sum(F(1, j) for j in range(1, z+1))
            power = sum(b for t, b in blocks.items() if t <= r)
            assert power*h <= total
            cases += 1
    return dict(Q=qmax, rows=len(bands), squarefree_expansions=len(blocks),
                cutoff_pairs=cases, total_additive=total, block_squares=blocks)


def run():
    c = relay.characters()[35]
    toy = {x for x in range(35) if c[x] == 1}
    t = level35(toy, c)
    assert t['size'] == 12 and t['squares'] == {1: 144, 5: 0, 7: 0, 35: 144}
    p = {i for i, flag in enumerate(relay.sieve(relay.N)) if flag}
    rows = relay.candidate_products(p)
    d, a = relay.witness(35, c, p, rows)
    record = json.loads(Path(__file__).with_name('relay-checks.json').read_bytes())
    prev, = (w for w in record['witnesses'] if w['conductor'] == 35)
    for label, s in [('D', d), ('A', a)]:
        assert sha256(relay.encode(s)).hexdigest() == prev[label+'_sha256']
    ds, av = level35(d, c), level35(a, c)
    gap = ds['signed']-av['signed']
    assert gap == prev['primitive_gap'] and gap > relay.T
    assert ds['squares'][35] >= len(d)**2
    return dict(multiplier=grid(128), toy_mod_35=t, shared_example=shared_factors(c),
                v35=dict(N=relay.N, C=0, tolerance=relay.T, passes_all_tests=False,
                         gap_at_35=gap, D=ds, A=av, row_check_on_A=check_rows(a, rows)))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O.')
    print(json.dumps(run(), indent=2))
