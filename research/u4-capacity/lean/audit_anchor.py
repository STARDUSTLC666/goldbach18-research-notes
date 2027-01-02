"""Build the small certificates for the intersections of all optimal swaps."""
from collections import Counter
import csv
from math import isqrt
from pathlib import Path

from audit_relay import sieve
from check_census import read_mask

ROOT = Path(__file__).resolve().parent


def generate(export=None):
    primes = {p for p, ok in enumerate(sieve(191520)) if ok}
    rows = list(csv.DictReader((ROOT/'census-cases.csv').read_text('ascii').splitlines()))
    lines = (ROOT/'census-sets.txt').read_text('ascii').splitlines()
    active = sorted(p for p in primes if p <= 437)
    divisors = [0]*191520
    for p in active:
        for i in range(p, len(divisors), p):
            divisors[i] |= 1 << p
    recipes = []
    if export is not None:
        export.mkdir(exist_ok=True, parents=True)
    for row, line in zip(rows, lines, strict=True):
        n = int(row['N'])
        t = isqrt(n)
        f = [x & ((1 << (t+1))-1) for x in divisors[:n]]
        pr = {p for p in primes if p < n}
        s = read_mask(line, n, row['mask_sha256'])
        d, a = pr-s, s-pr
        qlist = list(map(int, (row['unit_moduli']+' '+row['half_moduli']).split()))
        mask = 0
        for q in qlist:
            mask |= f[q]
        marked = {p for p in active if mask & f[p]}
        rough = {x for x in range(2, n) if x not in pr and 2*x != n and not f[x] & mask}
        compulsory = {x for x in rough if n-x not in rough}
        counts = Counter(f[x] for x in a)
        slack = {q: t+f[q].bit_count()-sum(v for k, v in counts.items() if k & f[q])
                 for q in range(1, t+1)}
        extra = sorted(p for p in active if p <= t and p not in marked and slack[p] == 0)
        for p in extra:
            assert sum(x % p == 0 for x in compulsory) == t+1
            compulsory.update({x for x in rough if n-x in rough and (n-x) % p == 0})
        gone = marked | set(extra) | {n-x for x in compulsory if n-x in pr}
        assert compulsory <= a and gone <= d
        spare = min(x for x in d if x > t and n-x not in s and 2*x != n)
        kept = pr-d
        fallback = min(kept)
        choices = {}
        for p in sorted(marked):
            forbid = [q for q in slack if slack[q] < 2 and q % p]
            # Preserve every affected constraint even if an unrelated small prime is restored.
            candidates = [y for y in range(2*p, n, p) if 2*y != n and y not in a and
                          n-y not in a and n-y not in rough and f[y] & mask == 1 << p and
                          not any(f[y] & f[q] for q in forbid)]
            if not candidates:
                raise ValueError((n, p, 'no replacement found'))
            choices[str(p)] = min(candidates, key=lambda y: (n-y in kept, f[y].bit_count(), y))
        recipes.append(dict(N=n, extra=extra, restore=spare, remove=fallback,
                            choices=choices, fixed_A=len(compulsory), fixed_D=len(gone)))
        if export is not None:
            for tag, data in [('A', compulsory), ('D', gone)]:
                (export/f'{n}-{tag}.txt').write_bytes(''.join(f'{x}\n' for x in sorted(data)).encode())
    return recipes


if __name__ == '__main__':
    import argparse
    import json
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--export', type=Path, help='Write the 74 sorted intersection lists.')
    args = ap.parse_args()
    if not __debug__:
        raise RuntimeError('Keep Python assertions enabled.')
    assert generate(args.export) == json.loads((ROOT/'anchor-recipes.json').read_text('ascii'))
    print('Reconstructed all 37 certificates.')
