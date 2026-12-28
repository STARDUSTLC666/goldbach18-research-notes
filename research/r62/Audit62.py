"""Finite replay in absolute coordinates. Proofs of the unbounded cases live in Lean."""
import ast
import re
from collections import Counter
from itertools import product
from math import isqrt
from pathlib import Path

root = Path(__file__).resolve().parent / 'new'
digits = range(73)
counts = Counter()
BASE = """--- 1RB 0RR 1RG 0LP 1LC 0LF 0RQ 0RO 0LJ 1LQ 0LD
0RO 0RH 0LK 1RI 0LJ 1RH 1LP 1LJ 1RP 1LL 1RN 1LM
1RN 1LK 0RO 1RN 0RD 1RA 0RO 1LC 1LE 1RQ 1RK 1LD""".split()


def action(x):
    if x is None or x == 0:
        return '???' if x is None else '---'
    assert x in digits
    return str((x-1) % 2) + 'LR'[(x-1)//2 % 2] + chr(65+(x-1)//4)


def template(s, a=None, b=None, r=None):
    m = BASE.copy()
    if s != 'Single':
        m[2], m[8], m[11] = '0LF', '1LH', ('1LR' if s == 'Fast' else '0LR')
        m[34], m[35] = action(r), ('0RO' if s == 'Fast' else '0RJ')
    m[22], m[24] = action(a), action(b)
    return m


def run(m, p, q, n):
    assert 1 <= p and 2 <= q and 0 <= n
    tape = set(range(p+1)) | set(range(p+2, p+q+3))
    head, state = 0, 'O'
    for _ in range(n):
        w, d, t = m[2*(ord(state)-65)+(head in tape)]
        assert w in '01'
        (tape.add if w == '1' else tape.discard)(head)
        head += 1 if d == 'R' else -1
        state = t
    return state, {i-head for i in tape}, head


def prime(k):
    return k > 1 and all(k % j for j in range(2, isqrt(k)+1))


def bounds(p, q):
    total = p+q
    if not any(prime(i) and prime(total-i) for i in range(2, p+1)):
        return total, total
    return total+2, total+6 if total % 2 else None


def check(m, mode, args):
    p, q, n = args[:3]
    s, bits, _ = run(m, p, q, n)
    if mode == 'stop':
        i, = args[3:]
        assert m[2*(ord(s)-65)+(0 in bits)] == '---'
        assert ((i <= 0 and (i in bits) != (i == -1)) or
                (i >= 1 and i not in bits and i+1 in bits))
    else:
        assert mode == 'meet'
        a, b, t = args[3:]
        assert (s, bits) == run(m, a, b, t)[:2]
        upper = bounds(p, q)[1]
        assert upper is not None
        assert (p+q-a-b) % 2 or upper < bounds(a, b)[0] or ((p,q) == (a,b) and n != t)
    counts[mode] += 1


def entries(text, make):
    found = set()
    for k, mode, args in re.findall(r'^\s*\(([\d, ()]+),\.(stop|meet) (.*)\)', text, re.M):
        key = ast.literal_eval(k)
        assert key not in found
        found.add(key)
        check(make(key), mode, list(map(int, re.findall(r'-?\d+', args))))
    return found


def read(s):
    return (root / (s+'62.lean')).read_text()


def go(s):
    data = read(s)
    gk = template(s, 56, 56)
    gk[12] = gk[20] = '???'
    check(gk, 'meet', [5,25,192,30,2,0])
    parts = data.split('  [\n')
    assert len(parts) == 4
    left = entries(parts[1], lambda d: template(s, a=d))
    right = entries(parts[2], lambda d: template(s, b=d))
    linked = entries(parts[3], lambda d: template(s, *d))
    pairs = [(a,b) for a,b in product(digits, repeat=2)
             if a not in left and b not in right and (a,b) not in linked]
    assert pairs == ast.literal_eval(re.search(r'List Duo := (.*)', data)[1])
    state, tape, _ = run(template(s, a=45), 7, 2, 17)
    assert state == 'L' and all(i > 0 for i in tape) and action(45) == '0LL'
    todo = [(a,b) for a,b in pairs if a != 45]
    print(s, 'left/right/linked', len(left), len(right), len(linked), 'pairs', len(pairs))
    if s == 'Single':
        assert not todo
        return
    by_side = read('Factor'+s).split('List (Digit × Cert) := [')
    assert len(by_side) == 3
    f = entries(by_side[1], lambda d: template(s, a=23, r=d))
    g = entries(by_side[2], lambda d: template(s, b=23, r=d))
    rows = [(a,b,r) for a,b in todo for r in digits
            if (a != 23 or r not in f) and (b != 23 or r not in g)]
    dead = entries(read(s+'Rows'), lambda k: template(s, *k))
    last = [k for k in rows if k not in dead]
    assert set(rows) == dead | set(last)
    print('  factors', len(f), len(g), 'rows', len(rows), 'dead', len(dead), 'rest', len(last))
    if s == 'Fast':
        assert not last
        return
    assert last == ast.literal_eval(re.search(r'List Triple := (.*)', read('Cycles'))[1])
    for key, n, period in zip(last[2:], [16,15,15,18,17,17,12,13,16,15,33,15,15],
                               [5,3,3,5,3,5,5,3,7,5,1,3,3], strict=True):
        m = template(s, *key)
        a, x, i = run(m, 5, 2, n)
        for k in (1, 2, 17, 50):
            b, y, j = run(m, 5, 2, n+k*period)
            assert a == b and abs(i-j) == k
            if j > i:
                assert y == {u-k for u in x}
            else:
                pivot = 0 if a == 'K' else 1
                assert y == {u if u <= pivot else u+k for u in x}


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    for name in ('Single', 'Fast', 'Mid'):
        go(name)
    print(counts, 'total', sum(counts.values()))
    print('OK. Run ExtendVerify62.py for the two expanding traces.')


def four(s):
    tab = template(s)
    tab[12] = tab[20] = '???'
    data = read('Four'+('One' if s == 'Single' else s))
    raw, target = data.split('Mask : Allow := ⟨')
    parts = raw.split('  [\n')
    lists = ast.literal_eval('['+target.split('⟩')[0]+']')
    assert len(parts) == 5 and len(lists) == 4
    volume = 1
    for j, spec, keep in zip((12,20,22,24),parts[1:],lists,strict=True):
        def fix(d):
            row = tab.copy()
            row[j] = action(d)
            return row
        bad = entries(spec,fix)
        if j in (22,24):
            selfloop = 45 if j == 22 else 49
            state, bits, _ = run(fix(selfloop),7 if j == 22 else 5,2,17 if j == 22 else 13)
            assert state == chr(65+j//2) and all(i > 0 for i in bits)
            assert action(selfloop) == '0L'+state
            bad.add(selfloop)
        assert keep == [d for d in digits if d not in bad]
        volume *= len(keep)
    print('  four', s, [len(x) for x in lists], volume)
    assert 59 in lists[0] and 64 in lists[1]
    factor = 1 if s == 'Single' else 73
    removed = len(lists[2])*len(lists[3])*factor
    return volume*factor, removed


if __name__ == '__main__':
    counts.clear()
    parts = [four(s) for s in ('Single','Fast','Mid')]
    volume = sum(n for n,_ in parts)
    joint = sum(m for _,m in parts)
    assert volume == 207633328
    print(counts, 'total', sum(counts.values()))
    assert joint == 175716 and volume-joint == 207457612
    print('product',volume,'joint reduction',joint)
    print('upper',volume-joint,'excluded at least',73**4*147-volume+joint)

