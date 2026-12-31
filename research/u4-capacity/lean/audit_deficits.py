"""Independent finite checks of residue deficits. Python 3.11+, standard library."""
import argparse
from itertools import product
from math import exp, fsum, gcd, isclose, prod
from pathlib import Path
import json


def masks():
    # Full unit group modulo 105. Keep a hit with probabilities 1/2, 1/3, 2/3.
    ps = 3, 5, 7
    dens = 2, 3, 3
    keep = 1, 1, 2
    units = [n for n in range(prod(ps)) if gcd(n, prod(ps)) == 1]
    assert len(units) == prod(p-1 for p in ps)
    rows = [[n % p - 1 for p in ps] for n in units]
    chances = [prod(d-k if j >> i & 1 else k for i, (k, d) in enumerate(zip(keep, dens)))
               for j in range(8)]
    assert sum(chances) == prod(dens)
    tables = values = checks = 0
    for R in product(*(range(1 << (p-1)) for p in ps)):
        tables += 1
        counts = [0] * 8
        direct = 0
        for row in rows:
            hit = sum((R[i] >> r & 1) << i for i, r in enumerate(row))
            x = prod(k if hit >> i & 1 else d for i, (k, d) in enumerate(zip(keep, dens)))
            y = sum(w for j, w in enumerate(chances) if not hit & j)
            assert x == y
            direct += x
            counts[hit] += 1
            values += 1
        mix = 0
        for j, w in enumerate(chances):
            survivors = sum(counts[h] for h in range(8) if not h & j)
            exact = prod(p - 1 - (R[i].bit_count() if j >> i & 1 else 0) for i, p in enumerate(ps))
            assert survivors == exact
            mix += w * survivors
            checks += 1
        expected = prod(d*(p-1) - (d-k)*r.bit_count()
                        for p, r, k, d in zip(ps, R, keep, dens))
        assert direct == mix == expected
        gain = sum((d-k)*r.bit_count() / (d*(p-1)) for p, r, k, d in zip(ps, R, keep, dens))
        assert mix <= len(units)*prod(dens)*exp(-gain) + 1e-10
    return dict(tables=tables, point_identities=values, density_identities=checks)


def thin(a, p):
    return {r for r in range(1, p) if 4*(p-1)*sum(n % p == r for n in a) <= len(a)}


def rows():
    moduli = (1, 2, 3, 4, 5, 6, 7, 8)
    primes = (2, 3, 5, 7)
    subsets = fibers = incidences = positive = ties = 0
    for mask in range(1 << 12):
        a = tuple(i+1 for i in range(12) if mask >> i & 1)
        subsets += 1
        for m in moduli:
            ps = [p for p in primes if m % p]
            rowsum = 0
            tab = {}
            for r in range(m):
                u = tuple(n for n in a if n % m == r)
                fibers += 1
                size = len(u)
                counts = {p: [0]*p for p in ps}
                for p in ps:
                    for n in u:
                        counts[p][n % p] += 1
                sparse = {p: thin(u, p) for p in ps}
                M60 = 0
                rowhits = 0
                for p in ps:
                    expected = set()
                    for v, count in enumerate(counts[p][1:], 1):
                        if 4*(p-1)*count <= size:
                            expected.add(v)
                            positive += int(count > 0)
                            ties += int(count > 0 and 4*(p-1)*count == size)
                            rowhits += count
                    assert expected == sparse[p]
                    M60 += (60 // (p-1))*len(expected)
                hits = [sum(n % p in sparse[p] for p in ps) for n in u]
                incidences += len(hits)
                assert sum(hits) == rowhits and 240*rowhits <= size*M60
                assert size * exp(-M60/240) <= fsum(exp(-t) for t in hits) + 1e-11
                # A finite check of the exponential rescaling, independent of the main estimate.
                tab[r] = exp(min(M60/240, 0.75))
                rowsum += size * tab[r]
            assert isclose(rowsum, fsum(tab[n % m] for n in a), abs_tol=1e-10)
    assert positive >= ties > 0
    return dict(subsets=subsets, moduli=len(moduli), fibers=fibers, incidence_checks=incidences,
                nonempty_thin=positive, positive_ties=ties)


def common():
    # The same exceptions continue to work when either column is enlarged.
    universe = (1, 2, 4, 7, 11, 13, 17, 19)
    sets = [tuple(x for i, x in enumerate(universe) if bits >> i & 1) for bits in range(256)]
    ps = (2, 3, 5, 7, 11, 13)
    cache = [[thin(a, p) for p in ps] for a in sets]
    changes = bounds = 0
    for i, a in enumerate(sets):
        for p, absent in zip(ps, cache[i]):
            for j, b in enumerate(sets):
                if i & ~j:
                    continue
                for r in set(range(1, p)) - absent:
                    assert 4*(p-1)*sum(n % p == r for n in b) > len(a)
                    changes += 1
    for left, right in product(cache, repeat=2):
        union = [len(x | y) for x, y in zip(left, right)]
        joint = sum(n * (60 // (p-1)) for n, p in zip(union, ps))
        upper = sum((len(x)+len(y)) * (60 // (p-1)) for x, y, p in zip(left, right, ps))
        assert joint <= upper
        for t in (1, 3, 6, 15, 30, 60):
            bad = sum(60*n >= t*(p-1) for n, p in zip(union, ps))
            assert bad*t <= joint
            bounds += 1
        for i, p in enumerate(ps, 1):
            assert 60*sum(union[:i]) <= p*joint
    return dict(column_pairs=len(sets)**2, superset_checks=changes, proportion_bounds=bounds,
                prime_initial_segments=len(sets)**2*len(ps))


def overlap():
    # Integer weights in units of 1/2. Two moduli and two overlapping extra groups.
    base = set(range(1, 13))
    groups = [{n for n in base if n % m == r} for m in (2, 3) for r in range(m)]
    groups += [{1, 5, 9}, {3, 7, 11}]
    bad_sets = [set(), base, {1, 2, 7}, {4, 8, 12}, {2, 3, 5, 7, 11}]
    tries = covers = 0
    for w in product(range(3), repeat=len(groups)):
        heights = {n: sum(v for v, g in zip(w, groups) if n in g) for n in base}
        covers += int(min(heights.values()) >= 2)
        for bad in bad_sets:
            counted = sum(v*len(bad & g) for v, g in zip(w, groups))
            assert counted == sum(heights[n] for n in bad)
            assert counted <= max(heights.values())*len(bad)
            tries += 1
    return dict(weight_vectors=3**len(groups), covers=covers, debit_checks=tries)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that assertions execute.")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write', action='store_true', help='Write the reference JSON.')
    opt = ap.parse_args()
    report = dict(mask_average=masks(), conditional_rows=rows(), shared_exceptions=common(),
                  fractional_cover=overlap())
    path = Path(__file__).with_name('deficits-checks.json')
    data = json.dumps(report, ensure_ascii=False, indent=2) + '\n'
    if opt.write:
        path.write_text(data, encoding='utf-8')
    else:
        assert report == json.loads(path.read_text(encoding='utf-8'))
    print(data, end='')


if __name__ == '__main__':
    main()
