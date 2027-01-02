"""Read the saved witnesses and verify the result independently of the search.

Uses a full ordered product, not the symmetry optimization in the generator.
All numerical comparisons are over the integers.
"""

import argparse
import csv
from hashlib import sha256
import json
from math import gcd, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def table(f):
    # Jacobi factors for the odd part, then choose the 2-part by odd parity.
    odd, v = f, 1
    while odd % 2 == 0:
        odd //= 2
        v *= 2
    assert v in (1, 4, 8)
    assert odd in (1, 3, 5, 7, 15, 21, 35, 105)

    def odd_part(x):
        s = 1
        for p in (3, 5, 7):
            if odd % p == 0:
                r = pow(x, (p-1)//2, p)
                s *= r if r <= 1 else -1
        return s

    def character(x):
        if gcd(x, f) != 1:
            return 0
        s = odd_part(x)
        if v == 4 or (v == 8 and odd_part(-1) == 1):
            s *= (-1)**((x-1)//2)
        if v == 8:
            s *= (-1)**((x*x-1)//8)
        return s

    out = [character(x) for x in range(f)]
    assert out[-1] == -1
    return out


def read_set(path, size, digest):
    data = path.read_bytes()
    assert sha256(data).hexdigest() == digest
    xs = list(map(int, data.splitlines()))
    assert xs == sorted(set(xs)) and len(xs) == size
    return set(xs)


def check(directory):
    summary = json.loads((ROOT/'relay-checks.json').read_text(encoding='utf8'))
    n, t = summary['N'], summary['T']
    assert n == 176400 == t*t and t == 420 and summary['C'] == 0
    primes = {x for x in range(2, n) if all(x % p for p in range(2, isqrt(x)+1))}
    assert len(primes) == summary['primes']
    failures = set()
    families = set()
    total = 0
    for item in summary['witnesses']:
        f, size = item['conductor'], item['size']
        assert f not in families and n % f == 0
        families.add(f)
        d, a = [read_set(directory/f'{k}-{f}.txt', size, item[k+'_sha256']) for k in ('D', 'A')]
        chi = table(f)
        assert d == {p for p in primes if chi[p % f] == 1}
        assert all(1 < x < n for x in a) and not a.intersection(primes)
        s = (primes-d) | a
        assert len(s) == len(primes) and s.isdisjoint({n-x for x in s})
        assert size-sum(chi[x % f] for x in a) == item['primitive_gap'] > t
        keep = primes-d
        good = {x for x in range(2, n) if x not in primes and
                n-x not in keep and 2*x != n and chi[x % f] > 0}
        qs = summary['shared_principal_moduli']
        assert qs == [210, 143, 323]
        clean = sum(all(gcd(x, q) == 1 for q in qs) for x in good)
        debit = sum(1 for q in qs for x in d if gcd(x, q) != 1)
        o = item['obstruction']
        assert (len(good), clean, debit) == (o['positive'], o['screened_positive'], o['principal_debit'])
        assert size-len(good)-t == o['alone_margin']
        assert size-(clean+debit+4*t) == o['margin'] == size-o['allowed'] > 0
        path = directory/f'tests-{f}.csv'
        assert sha256(path.read_bytes()).hexdigest() == item['test_log_sha256']
        with path.open(encoding='ascii', newline='') as fp:
            entries = list(csv.reader(fp))[1:]
        assert len(entries) == t
        misses, tested, worst, depths = [], 0, 0, {}
        for expected, line in enumerate(entries, 1):
            q, principal, gap, scale, j, mass, limit = map(int, line)
            assert q == expected and 0 <= j <= 12
            units = [x for x in range(q) if gcd(x, q) == 1]
            tested += len(units)
            diff = [0]*q
            for x in s:
                diff[x % q] -= 1
            for x in primes:
                diff[x % q] += 1
            assert abs(sum(diff[x] for x in units)) == principal <= t
            worst = max(worst, principal)
            if q % f == 0:
                u = tuple(chi[x % f] for x in units)
                assert sum(u) == 0 and (q, u) not in failures
                assert sum(diff[x]*chi[x % f] for x in units) == gap > t
                assert scale == len(units)
                failures.add((q, u))
                misses.append(q)
            else:
                assert (scale, gap) == (1, 0)
            w = [0]*q
            for x in units:
                w[x] = scale*diff[x] - gap*chi[x % f]
            for _ in range(j):
                pair = [0]*q
                for x in units:
                    for y in units:
                        pair[x*y % q] += w[x]*w[y]
                w = pair
            assert sum(map(abs, w)) == mass <= limit == (scale*t)**(2**j)
            depths[str(j)] = depths.get(str(j), 0)+1
        assert depths == item['depth_counts'] and worst == item['max_principal']
        assert tested == 53656 == summary['pairs_of_modulus_and_character']
        assert misses == item['failed_lifts'] and tested-len(misses) == item['passed']
        total += tested
    assert summary['minimum_extra_tests_for_these_families'] == len(families) == 15
    assert min(x['obstruction']['margin'] for x in summary['witnesses']) == summary['min_margin']
    print(f'{len(families)} families, {total} tests, {len(failures)} failures. All checks passed.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O.')
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('tables', type=Path)
    check(p.parse_args().tables)
