"""Verify the exact minimum distance from each fixed U4 witness to a failed test."""

from collections import Counter
import csv
from functools import lru_cache
from fractions import Fraction
from hashlib import sha256
import json
from math import factorial, gcd, isqrt
from pathlib import Path
import base64
import zlib

import numpy as np


ROOT = Path(__file__).resolve().parent
S = 10**10
PI_NUM, PI_DEN = 3141592653589793, 10**15
ERR = 14  # coordinate error in units of 1/S for a single root


def check_constants():
    # Machin's formula. Alternating sums through 12 and 13 terms enclose each arctangent.
    def arc(d, k):
        return sum(Fraction((-1)**j, (2*j+1)*d**(2*j+1)) for j in range(k))
    p = Fraction(PI_NUM, PI_DEN)
    assert p < 16*arc(5, 12)-4*arc(239, 13)
    assert 16*arc(5, 13)-4*arc(239, 12) < p+Fraction(1, PI_DEN)
    assert Fraction(2**24, factorial(24))+Fraction(1, PI_DEN) < Fraction(1, S)


@lru_cache(None)
def roots(m):
    def point(i):
        k, r = divmod(4*i, m)
        num, den = PI_NUM*r, PI_DEN*2*m
        def series(start):
            return sum(((-1)**j*S*num**d)//(den**d*factorial(d))
                       for j in range(12) for d in [start+2*j])
        x, y = series(0), series(1)
        return ((x, y), (-y, x), (-x, -y), (y, -x))[k]
    xy = [point(i) for i in range(m)]
    assert all(abs(x) <= S+ERR and abs(y) <= S+ERR for x, y in xy)
    return xy


def characters(q):
    # Use the opposite order from the search. Check the resulting homomorphisms
    # on a generating set, independently of the extension formula.
    units = [x for x in range(q) if gcd(x, q) == 1]
    m = len(units)
    group, generators = [1 % q], []
    rows = np.zeros((1, 1), dtype=np.int64)
    for a in reversed(units):
        if a in group:
            continue
        generators.append(a)
        b, k = a, 1
        while b not in group:
            b, k = b*a % q, k+1
        assert m % k == 0
        offset, remainder = np.divmod(rows[:, group.index(b)], k)
        assert not remainder.any()
        block = np.concatenate([rows+j*offset[:, None] for j in range(k)], axis=1)
        shift = np.repeat(np.arange(k)*(m//k), len(group))
        rows = np.concatenate([(block+j*shift) % m for j in range(k)])
        group = [x*pow(a, j, q) % q for j in range(k) for x in group]
    assert sorted(group) == units and rows.shape == (m, m)
    assert len({row.tobytes() for row in rows}) == m and not rows[0].any()
    pos = {x: j for j, x in enumerate(group)}
    for a in generators:
        assert np.array_equal(rows[:, [pos[x*a % q] for x in group]],
                              (rows+rows[:, [pos[a]]]) % m)
    return group, rows


def support(n, x, y, mass, r, exps, m):
    # Exact integer inequalities. A change in either set contributes u-v.
    # Bounds of the coordinate square are converted to a Euclidean error by l1.
    budget = isqrt(n*S*S)
    cap = budget-2*r*S-2*mass*ERR
    if cap >= 0 and x*x+y*y <= cap*cap:
        return 0
    verts = [roots(m)[j] for j in set(map(int, exps))]+[(0, 0)]
    cap = budget-2*(mass+2*r)*ERR
    assert cap > 0
    for a, b in verts:
        for c, d in verts:
            assert (x+r*(a-c))**2+(y+r*(b-d))**2 <= cap*cap, (n, r)
    return 1


def failing(n, d, a, record):
    q, e = record['q'], record['exponents']
    assert 2 <= q <= isqrt(n) and len(e) == q
    units = [x for x in range(q) if gcd(x, q) == 1]
    m = len(units)
    assert all((0 <= j < m) if gcd(x, q) == 1 else j == -1 for x, j in enumerate(e))
    assert len({e[x] for x in units}) > 1
    for x in units:
        for y in units:
            assert e[x*y % q] == (e[x]+e[y]) % m
    z = [roots(m)[i] if i != -1 else (0, 0) for i in e]
    def energy(dels):
        w = Counter(x % q for x in a)
        w.subtract(x % q for x in dels)
        u, v = (sum(z[x][i]*w[x] for x in w) for i in (0, 1))
        return u*u+v*v
    new = (d-set(record['restore'])) | set(record['remove'])
    error = 2*(len(a)+len(d))*ERR
    lo = isqrt(energy(new))-error
    hi = isqrt(energy(d))+1+error
    assert lo > 0 and lo*lo > n*S*S
    assert hi*hi <= n*S*S
    return len(set(e)-{-1}), hi, lo


def read_cases(records):
    rows = list(csv.DictReader((ROOT/'census-cases.csv').read_text('ascii').splitlines()))
    masks = (ROOT/'census-sets.txt').read_text('ascii').splitlines()
    assert [z['N'] for z in records] == list(range(176400, 191521, 420))
    all_p = {x for x in range(2, 191520) if all(x % d for d in range(2, isqrt(x)+1))}
    for record, row, line in zip(records, rows, masks, strict=True):
        n, k, r = record['N'], record['maximum'], record['changes']
        id_, bits = line.split()
        assert int(id_) == int(row['N']) == n and k == int(row['maximum'])
        raw = zlib.decompress(base64.b64decode(bits, validate=True))
        assert sha256(raw).hexdigest() == row['mask_sha256']
        s = {8*i+b for i, x in enumerate(raw) if x for b in range(8) if x & (1 << b)}
        p = {x for x in all_p if x < n}
        d, a = p-s, s-p
        assert len(d) == len(a) == k and min(s) >= 2 and max(s) < n
        x, y = (set(record[tag]) for tag in ('restore', 'remove'))
        assert len(x) == len(y) == r and r > 0 and x <= d and y <= p-d
        assert len(record['restore']) == len(record['remove']) == r
        assert min(x | y) > isqrt(n)
        new = (d-x) | y
        assert len(new) == k and len(d-new) == r
        for t in (s, (p-new) | a):
            assert len(t) == len(p) and all(n-u not in t for u in t)
        # Both deletion sets agree on every prime <= sqrt(n).
        assert {x for x in p if x*x <= n} <= d & new
        order, before, after = failing(n, d, a, record)
        yield [n, np.array(sorted(d)), np.array(sorted(a)), r, record['q'], order,
               before, after, 0, 0, 0, np.array(sorted(new)), 0, 0, 0]


def verify():
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled.')
    check_constants()
    records = json.loads((ROOT/'beacon-switches.json').read_text('ascii'))
    data = list(read_cases(records))
    assert max(2*len(t[1]) for t in data)*(S+ERR) < 2**63
    for q in range(1, 438):
        group, exps = characters(q)
        m = len(group)
        xy = np.array(roots(m), dtype=np.int64)
        rows = [row for row in data if row[0] >= q*q]
        diff = np.array([np.bincount(a % q, minlength=q)-np.bincount(d % q, minlength=q)
                         for n, d, a, *_ in rows], dtype=np.int64)
        changed = np.array([np.bincount(row[2] % q, minlength=q)-np.bincount(row[11] % q, minlength=q)
                            for row in rows], dtype=np.int64)
        units = diff[:, group]
        updated = changed[:, group]
        squarefree = all(q % (j*j) for j in range(2, isqrt(q)+1))
        # Each integer dot product has absolute sum <= 2*k*(S+ERR).
        x, y = (units @ xy[:, i][exps].T for i in (0, 1))
        vx, vy = (updated @ xy[:, i][exps].T for i in (0, 1))
        for j, row in enumerate(rows):
            n, d, a, r = row[:4]
            assert int(units[j].sum())**2 <= n and units[j].sum() == updated[j].sum()
            if squarefree and gcd(n, q) == 1:
                row[13] = max(row[13], abs(int(diff[j, n % q])))
                row[14] = max(row[14], abs(int(changed[j, n % q])))
            mass = 2*len(a)
            row[8] += m-1
            for i in range(1, m):
                u, v = int(x[j, i]), int(y[j, i])
                row[9] += support(n, u, v, mass, r-1, exps[i], m)
                val = isqrt(int(vx[j, i])**2+int(vy[j, i])**2)
                if val-2*mass*ERR > isqrt(n*S*S):
                    row[12] += 1
                else:
                    assert val+1+2*mass*ERR <= isqrt(n*S*S), (n, q, i)
                row[10] = max(row[10], isqrt(u*u+v*v)+1+2*mass*ERR)
    assert sum(row[8] for row in data) == 2067732-15846
    out = ['N,maximum,changes,failing_q,order,before_upper,after_lower,nonprincipal,vertex_checks,all_before_upper,failed_after,target_max_before,target_max_after']
    def decimal(k):
        return f'{k//S}.{k%S:010d}'
    for n, d, a, r, q, order, before, after, count, corners, worst, _, failed, old_gap, new_gap in data:
        assert failed >= 1
        assert worst**2 <= n*S*S
        out.append(','.join(map(str, (n, len(a), r, q, order, decimal(before), decimal(after),
                                     count, corners, decimal(worst), failed, old_gap, new_gap))))
    return '\n'.join(out)+'\n'


if __name__ == '__main__':
    report = verify()
    assert report.encode('ascii') == (ROOT/'beacon-results.csv').read_bytes()
    print('Verified all 37 minimum distances. 2051886 nonprincipal and 15846 principal tests.')
