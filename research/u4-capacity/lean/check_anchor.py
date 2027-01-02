"""Verify the two exact intersections for each of 37 independent finite targets."""

import argparse
from collections import Counter
import csv
import io
import json
from math import gcd, isqrt, prod
from pathlib import Path

import check_beacon as beacon


ROOT = Path(__file__).resolve().parent


def unavoidable(n, t, k, p, data, recipe):
    # Twice the weighted upper bound leaves strictly fewer than two units of slack.
    whole = list(map(int, data['unit_moduli'].split()))
    halves = list(map(int, data['half_moduli'].split()))
    weights = {q: 2 for q in whole}
    weights.update({q: 1 for q in halves})
    assert len(weights) == len(whole)+len(halves)
    assert weights and all(1 <= q <= t for q in weights)
    factors = {q: {i for i in range(2, q+1) if i in p and q % i == 0} for q in weights}
    marked = set.union(*factors.values())
    for i in marked:
        assert sum(w for q, w in weights.items() if q % i == 0) >= 2
    mask = prod(marked)
    slots = {}
    for x in range(2, n):
        if x not in p and 2*x != n and gcd(x, mask) == 1:
            slots.setdefault(min(x, n-x), []).append(x)
    twice = 2*len(slots)+sum(w*(t+len(factors[q])) for q, w in weights.items())
    assert 2*k <= twice < 2*(k+1)
    # Every rough slot needs a rough endpoint. Every marked prime has to be deleted.
    fixed = {ends[0] for ends in slots.values() if len(ends) == 1}
    singles = len(fixed)
    small = marked.copy()
    for i in recipe['extra']:
        assert i in p and i <= t and i not in small
        assert sum(x % i == 0 for x in fixed) == t+1
        small.add(i)
        # The prime modulus i permits no further multiple in A.
        for ends in slots.values():
            if len(ends) == 2 and any(x % i == 0 for x in ends):
                free = [x for x in ends if x % i]
                assert len(free) == 1
                fixed.add(free[0])
    mandatory = small | {n-x for x in fixed if n-x in p}
    return fixed, mandatory, marked, singles, len(slots)


def edits(n, p, d, a, fixed, mandatory, marked, recipe):
    t = isqrt(n)
    assert len(a) == len(d) and fixed <= a and mandatory <= d
    kept = p-d
    original = kept | a
    assert len(original) == len(p) and all(n-x not in original for x in original)
    assert all(x in p and x < n for x in d)
    assert all(2 <= x < n and x not in p for x in a)
    choices = {int(i): v for i, v in recipe['choices'].items()}
    assert set(choices) == marked
    backup = recipe['restore']
    fallback = recipe['remove']
    assert backup in d and backup > t and n-backup not in original and fallback in kept
    # Bit q is set exactly when an entry is a nonunit modulo q.
    flags = [0]*n
    for i in range(2, t+1):
        if i in p:
            bits = sum(1 << q for q in range(i, t+1, i))
            for j in range(i, n, i):
                flags[j] |= bits
    weights = Counter(flags[x] for x in a)
    weights.subtract(flags[x] for x in d)
    slack0 = slack1 = 0
    for q in range(1, t+1):
        gap = sum(count for key, count in weights.items() if key & (1 << q))
        assert -t+2 <= gap <= t
        if gap == t:
            slack0 |= 1 << q
        if gap == t-1:
            slack1 |= 1 << q

    def alternate(x):
        for i in sorted(marked):
            if x % i == 0:
                return choices[i]
        return n-x

    def check(x, y, restore, remove):
        # A zero denotes no change on that side. Each table keeps its size.
        assert bool(x) == bool(y) and bool(restore) == bool(remove)
        if x:
            assert x in a and 2 <= y < n and y not in a and y not in p
        if restore:
            assert restore in d and remove in kept
        for z in (y, restore):
            if z:
                assert n-z not in (y, restore)
                assert n-z not in original or n-z in (x, remove)
        # The change of the signed nonunit count is in [-2, 2].
        plus, minus = flags[y], flags[x]
        other, less = flags[restore], flags[remove]
        twice = plus & other
        zero = ~(minus | less)
        increased = ((plus | other) & zero) | (twice & ~(minus & less))
        assert not (slack0 & increased) and not (slack1 & twice & zero), (n, x, y, restore, remove)

    for x in sorted(a-fixed):
        y = alternate(x)
        remove = n-y if n-y in kept else 0
        restore = backup if remove else 0
        check(x, y, restore, remove)
        yield 'A', x, x, y, restore, remove
    for restore in sorted(d-mandatory):
        x = n-restore if n-restore in a else 0
        if x:
            assert x not in fixed
        y = alternate(x) if x else 0
        remove = n-restore if n-restore in kept else (n-y if y and n-y in kept else fallback)
        check(x, y, restore, remove)
        yield 'D', restore, x, y, restore, remove


def verify(export=None):
    if not __debug__:
        raise RuntimeError('Keep Python assertions enabled.')
    # Re-run the v39 integer Fourier bounds, without trusting its printed table.
    cert = beacon.verify()
    assert cert.encode('ascii') == (ROOT/'beacon-results.csv').read_bytes()
    bands = list(csv.DictReader(io.StringIO(cert)))
    rows = list(csv.DictReader((ROOT/'census-cases.csv').read_text('ascii').splitlines()))
    before = list(beacon.read_cases(json.loads((ROOT/'beacon-switches.json').read_text('ascii'))))
    recs = json.loads((ROOT/'anchor-recipes.json').read_text('ascii'))
    assert len(rows) == len(recs) == 37
    if export is not None:
        export.mkdir(parents=True, exist_ok=True)
    all_p = {x for x in range(2, 191520) if all(x % i for i in range(2, isqrt(x)+1))}
    out = ['N,K,rough_slots,singletons,extra_fixed_A,fixed_A,fixed_D,optional_A,optional_D,edits,changed_both']
    for rec, data, band, base in zip(recs, rows, bands, before, strict=True):
        n, k = int(data['N']), int(data['maximum'])
        assert n == rec['N'] == int(band['N']) == base[0] and k == int(band['maximum'])
        # After at most one exchange per side, each character sum moves by at most four.
        scale = 10**10
        assert (int(band['all_before_upper'].replace('.', ''))+4*scale)**2 <= n*scale**2
        d, a = set(map(int, base[1])), set(map(int, base[2]))
        p = {i for i in all_p if i < n}
        fixed, mandatory, marked, singles, slots = unavoidable(n, isqrt(n), k, p, data, rec)
        assert (len(fixed), len(mandatory)) == (rec['fixed_A'], rec['fixed_D'])
        options = list(edits(n, p, d, a, fixed, mandatory, marked, rec))
        assert len(d) == len(a) == k
        assert {x for tag, x, *_ in options if tag == 'A'} == a-fixed
        assert {x for tag, x, *_ in options if tag == 'D'} == d-mandatory
        if export is not None:
            for tag, ids in [('A', fixed), ('D', mandatory)]:
                assert (export/f'{n}-{tag}.txt').read_text('ascii').splitlines() == list(map(str, sorted(ids)))
            with (export/f'{n}-alternatives.csv').open('w', encoding='ascii', newline='') as f:
                writer = csv.writer(f, lineterminator='\n')
                writer.writerow(['side', 'omitted', 'take_out_A', 'add_to_A', 'restore_prime', 'remove_prime'])
                writer.writerows(options)
        both = sum(bool(x and r) for _, _, x, _, r, _ in options)
        out.append(','.join(map(str, (n, k, slots, singles, len(fixed)-singles,
                                     len(fixed), len(mandatory), k-len(fixed), k-len(mandatory),
                                     len(options), both))))
    return '\n'.join(out)+'\n'


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--export', type=Path, help='Directory prepared by audit_anchor.py --export.')
    args = ap.parse_args()
    report = verify(args.export)
    assert report.encode('ascii') == (ROOT/'anchor-results.csv').read_bytes()
    print('Verified both exact intersections and all individual alternatives for 37 targets.')
