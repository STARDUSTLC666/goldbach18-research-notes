"""Finite validation of the five distributed tables with an absolute head.
Usage: python3 audit.py. No dependency on Lean or on the proof helpers.
"""
from math import isqrt
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent


def parse(mode):
    rows = (HERE / f'table-{mode}.txt').read_text().strip().split('_')
    t = {}
    assert len(rows) == (15 if mode == 'small' else 16)
    for i, row in enumerate(rows):
        assert len(row) == 6
        for bit in (0, 1):
            w, d, q = row[3 * bit:3 * bit + 3]
            if w == '-':
                assert d == q == '-'
                continue
            assert w in '01' and d in 'LR' and 0 <= ord(q)-65 < len(rows)
            t[chr(65+i), bit] = (int(w), 1 if d == 'R' else -1, q)
    # Cross-check exported entries against the logical source and state map.
    order = 'NABDEFGHIJKLMPQ'
    enc = dict(zip(order, 'ABCDEFGHIJKLMNO'))
    a, b = '00' if mode == 'small' else mode
    enc.update(X='P' if a == '1' else 'C', O='P' if b == '1' else 'C')
    rules = (HERE / 'src/SwitchCore.lean').read_text()
    pattern = r'  \| (\w), (\w+) => some \((\w+),(\w+),(\w+)\)'
    found = re.findall(pattern, rules)
    assert len(found) == 32
    for x, c, w, d, u in found:
        assert t[enc[x], c == 'true'] == (int(w == 'true'), 1 if d == 'true' else -1, enc[u])
    assert len(t) == (30 if mode == 'small' else 31)
    if mode != 'small':
        assert ('P', 0) not in t and t['P', 1] == (1, 1, 'C')
    return t


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def solve(n):
    return next(((p, n-p) for p in range(n-2, 1, -1) if prime(p) and prime(n-p)), None)


def simulate(mode, t, n, answer):
    ones = {n-4, n-2}
    h, state, steps = 0, 'A', 0
    while not (state in ('C', 'P') and h not in ones and h-1 not in ones):
        w, d, state = t[state, h in ones]
        (ones.add if w else ones.discard)(h)
        h += d
        steps += 1
        assert steps < 50000000
    assert n <= steps+3
    assert (h+2 not in ones) == bool(answer)
    if answer:
        p, q = answer
        expected = set(range(-n-2, -q-3)) | set(range(-q-2, -3))
    else:
        expected = set(range(2, n))
    assert {x-h for x in ones} == expected
    stop = mode != 'small' and mode[0 if answer else 1] == '1'
    if stop:
        assert (state, 0) not in t
    else:
        original = state, h, ones.copy()
        for i in range(2):
            w, d, state = t[state, h in ones]
            (ones.add if w else ones.discard)(h)
            h += d
            assert ((state, h, ones) == original) == (i == 1)
    return steps


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions are required')
    modes = {m: parse(m) for m in ('small', '00', '10', '01', '11')}
    cases = list(range(4, 51)) + [62, 98]
    print('n answer first_signal_step')
    for n in cases:
        ans = solve(n)
        ts = [simulate(m, t, n, ans) for m, t in modes.items()]
        assert len(set(ts)) == 1
        print(n, '%d+%d' % ans if ans else 'NONE', ts[0])
    print('PASS', len(cases), 'inputs x', len(modes), 'tables')
