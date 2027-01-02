"""Find minimum changes to fixed U4 witnesses. Use check_beacon.py for the integer proof."""

from collections import Counter
import csv
import json
from math import gcd, isqrt, sqrt
from pathlib import Path

import numpy as np

from audit_relay import sieve
from check_census import read_mask

ROOT = Path(__file__).resolve().parent


def group(q):
    units = [j for j in range(q) if gcd(q, j) == 1]
    m = len(units)
    u = [1 % q]
    e = np.zeros((1, 1), dtype=np.int64)
    for a in units:
        if a in u:
            continue
        powers = [1]
        while (b := powers[-1]*a % q) not in u:
            powers.append(b)
        k = len(powers)
        h = e[:, u.index(b)]
        assert np.all(h % k == 0) and m % k == 0
        choices = (h[None, :]//k + np.arange(k)[:, None]*(m//k)).reshape(-1)
        e = np.concatenate([np.tile(e, (k, 1)) + i*choices[:, None] for i in range(k)], axis=1) % m
        u = [(x*w) % q for w in powers for x in u]
    assert set(u) == set(units) and e.shape == (m, m)
    return np.array(u), e


def sets():
    p = {i for i, ok in enumerate(sieve(191520)) if ok}
    masks = (ROOT/'census-sets.txt').read_text('ascii').splitlines()
    rows = list(csv.DictReader((ROOT/'census-cases.csv').read_text('ascii').splitlines()))
    for row, line in zip(rows, masks, strict=True):
        n = int(row['N'])
        s = read_mask(line, n, row['mask_sha256'])
        pr = {x for x in p if x < n}
        yield n, pr, pr-s, s-pr


def generate():
    data = list(sets())
    pairs = [(n, np.array(sorted(d)), np.array(sorted(a))) for n, _, d, a in data]
    top = [None for _ in data]
    for q in range(3, 438):
        u, e = group(q)
        m = len(u)
        chars = np.exp(2j*np.pi*np.arange(m)/m)[e]
        delta = np.array([(np.bincount(a % q, minlength=q)-np.bincount(d % q, minlength=q))[u]
                          for n, d, a in pairs])
        values = delta @ chars.T
        for j, (n, _, _) in enumerate(pairs):
            if q*q > n:
                continue
            i = 1+int(np.argmax(abs(values[j, 1:])))
            mag = abs(values[j, i])
            # Fix the representative in a tie and always prefer the smaller modulus.
            if top[j] is not None and mag <= top[j][0] + 1e-7:
                continue
            i = next(k for k in range(1, m) if abs(values[j, k]) >= mag - 1e-7)
            ch = np.full(q, -1, dtype=np.int64)
            ch[u] = e[i]
            top[j] = (mag, q, ch.tolist())
    results = []
    for (n, p, d, a), (mag, q, exps) in zip(data, top, strict=True):
        m = sum(x >= 0 for x in exps)
        z = [np.exp(2j*np.pi*x/m) if x >= 0 else 0j for x in exps]
        count = Counter(x % q for x in a)
        count.subtract(x % q for x in d)
        w = sum(count[i]*z[i] for i in range(q))
        assert abs(abs(w)-mag) < 1e-6
        score = [round(float((v*w.conjugate()).real), 7) for v in z]
        restore = sorted((x for x in d if x > isqrt(n) and n-x not in p and n-x not in a),
                         key=lambda x: (-score[x % q], x))
        remove = sorted((y for y in p-d if y > isqrt(n)), key=lambda y: (score[y % q], y))
        for k in range(1, min(len(restore), len(remove))+1):
            w += z[restore[k-1] % q] - z[remove[k-1] % q]
            if abs(w) > sqrt(n)+1e-8:
                results.append(dict(N=n, maximum=len(a), changes=k, q=q,
                                    restore=restore[:k], remove=remove[:k], exponents=exps))
                break
        else:
            raise RuntimeError(n)
    return results


if __name__ == '__main__':
    assert __debug__
    got = generate()
    want = json.loads((ROOT/'beacon-switches.json').read_text('ascii'))
    assert got == want
    print('Reconstructed', len(got), 'changesets. Run check_beacon.py for rigorous verification.')
