"""Independently check the finite character identities, using only the standard library."""

import cmath
import json
import math
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path

from audit_trace import characters, conductor, weights

PRIMES = {n for n, p in enumerate(weights(128)[0]) if p}


def close(x, y):
    if abs(x-y) > 1e-7:
        raise AssertionError((x, y))


@lru_cache(None)
def spectrum(q):
    if q == 1:
        return {0}, {(0,): ([1+0j], 1, False)}
    units = [j for j in range(1, q) if math.gcd(j, q) == 1]
    phi = len(units)
    divisors = [d for d in range(1, q+1) if q % d == 0]
    roots = [cmath.exp(2j*math.pi*k/phi) for k in range(phi)]
    rows = {}
    for c in characters(q, units):
        r = [0j]*q
        for j, k in zip(units, c):
            r[j] = roots[k]
        f = conductor(c, units, divisors)
        odd = c[-1] != 0
        if odd and q in PRIMES:
            assert f == q
        rows[c] = (r, f, odd)
    return set(units), rows


def hit(q, x, p):
    return (x != p and (x-p) % q == 0) or (x+p) % q == 0


def count(q, U, V):
    return sum(hit(q, x, p) for x in U for p in V)


def families(n, P, D, A, stats):
    units, rows = spectrum(n)
    phi = len(units)
    P = P & units
    terms = {c: (sum(r[x] for x in P).conjugate() *
                 (sum(r[x] for x in D)-sum(r[x] for x in A))).real
             for c, (r, _, _) in rows.items()}
    for m in range(1, n+1):
        if n % m:
            continue
        mod_phi = len(spectrum(m)[0])
        subgroup = [c for c, (_, f, _) in rows.items() if m % f == 0]
        assert len(subgroup) == mod_phi
        diag = mod_phi * len(D & units)
        collisions = count(m, D, P) + count(m, A, P)
        for c, (twist, _, _) in rows.items():
            family = {tuple((j+k) % phi for j, k in zip(c, v)) for v in subgroup}
            assert len(family) == mod_phi and family <= rows.keys()
            for odd in (False, True):
                block = [k for k in family if rows[k][2] == odd]
                total = 2*sum(terms[k] for k in block)
                low = 2*sum(terms[k] for k in block if rows[k][1]**2 <= n)
                high = 2*sum(terms[k] for k in block if rows[k][1]**2 > n)
                sign = (-1 if odd else 1)*(-1 if rows[c][2] else 1)
                direct = mod_phi * sum(
                    (1 if x in D else -1) * (twist[p].conjugate()*twist[x]).real *
                    (int((p-x) % m == 0) + sign*int((p+x) % m == 0))
                    for p in P for x in D | A)
                close(total, direct)
                close(high, direct-low)
                assert abs(total-diag) <= 2*mod_phi*collisions+1e-7
                stats['translated_parity_checks'] += 1


def auxiliary(n, P, D, A, stats):
    data = []
    Z = D | A
    for q in range(1, n+1):
        units, rows = spectrum(q)
        phi = len(units)
        odd = [r for r, _, odd in rows.values() if odd]
        unit = lambda x: x % q in units
        diagonal = phi * sum(map(unit, Z))
        pairs = count(q, Z, Z)
        cross = count(q, Z, P)
        for j, w in enumerate(([1]*n, [(-1)**(x//3) for x in range(n)],
                               [cmath.exp(2j*math.pi*x*x/17) for x in range(n)])):
            mixed = 0
            energy = 0
            for r in odd:
                d = sum(w[x]*r[x % q] for x in D) - sum(w[x]*r[x % q] for x in A)
                p = sum(w[x]*r[x % q] for x in P)
                mixed += 2*(p.conjugate()*d).real
                energy += 2*abs(d)**2
            # Use the signed histogram modulo q, independently of the character enumeration.
            hist = [0]*q
            for x in Z:
                if unit(x):
                    hist[x % q] += w[x]*(1 if x in D else -1)
            direct = phi*sum((w[x].conjugate()*(hist[x % q]-hist[-x % q])).real
                             for x in P if unit(x))
            squares = phi*sum(abs(hist[r]-hist[-r % q])**2 for r in units)/2
            close(mixed, direct)
            close(energy, squares)
            assert abs(energy-diagonal) <= phi*pairs+1e-7
            assert abs(mixed-phi*sum(map(unit, D))) <= phi*cross+1e-7
            if q in PRIMES:
                assert abs(energy-2*phi*len(D)) <= phi*pairs+2*n+1e-7
            stats['phase_and_modulus_checks'] += 1
            if not j and q in PRIMES and n == 128:
                for label, t in [('L', math.log(n)), ('ell', math.log(math.log(n)))]:
                    if n/(2*t) <= q <= n/t and q*q > n:
                        data.append({'q':q, 'band':label, 'energy':round(energy),
                                     'diagonal':diagonal, 'full_main_term':2*phi*len(D),
                                     'off_diagonal_pairs':pairs})
    return data


def check(n, D, A, stats):
    P = PRIMES & set(range(2, n))
    S = (P-D) | A
    assert D <= P and A <= set(range(2, n))-P and len(A) == len(D)
    assert not any(n-x in S for x in S)
    ok = all(abs(sum(r[x % q] for x in D)-sum(r[x % q] for x in A)) <= math.sqrt(n)+1e-9
             for q in range(1, math.isqrt(n)+1) for r, _, _ in spectrum(q)[1].values())
    stats['pair_free_sets'] += 1
    stats['passes_C_zero'] += int(ok)
    families(n, P, D, A, stats)
    return auxiliary(n, P, D, A, stats)


def main():
    stats = Counter()
    for n in range(4, 17, 2):
        P = PRIMES & set(range(2, n))
        for seq in combinations(range(2, n), len(P)):
            S = set(seq)
            stats['candidates'] += 1
            if any(n-x in S for x in S):
                continue
            check(n, P-S, S-P, stats)
    extra = Counter()
    D, A = {5, 19, 23, 31, 61}, {9, 33, 35, 51, 63}
    data = check(128, D, A, extra)
    assert extra['passes_C_zero'] == 1 and {r['band'] for r in data} == {'L', 'ell'}
    return {'exhaustive_even_4_through_16':dict(stats),
            'example':{'N':128, 'D':sorted(D), 'A':sorted(A), 'checks':dict(extra),
                       'unweighted_prime_bands':data},
            'scope':'Finite identities and collision bounds only. No test of asymptotic thresholds.'}


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Use Python without -O.')
    result = main()
    record = Path(__file__).with_name('orbit-checks.json')
    if record.exists():
        assert json.loads(record.read_text(encoding='utf8')) == result
    print(json.dumps(result, indent=2, sort_keys=True))
