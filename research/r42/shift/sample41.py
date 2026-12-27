"""Finite, independent regression examples for Family41 and ShiftCounter41."""
from itertools import product
from math import isqrt

def machine(i, j, r, light=False):
    table = ("1R8 1R0 0L2 1R14 1L2 0L3 1L4 1L3 0R0 0R5 1R6 1R5 1L1 0R6 "
             "0L1 0R7 1R10 0L13 0R7 0R9 0R12 1L11 0L10 1L11 0R15 0R1 "
             "1R9 0R13 x 0R7 0L16 0R16 1L17 1R16 0L16 0L18 1L10 1L18").split()
    table[30] = str(int(light)) + ('L16' if r < 2 else 'L17')
    table[34] = ['0L16', '1L17', '1L16', '1L17'][r]
    for row in ([0, 5] if i else []) + ([6, 8, 9] if j else []):
        a = row * 2
        table[a], table[a + 1] = table[a + 1], table[a]
    if i:
        table[5:8] = ['1L3', '0L4', '0L3']
    if j:
        table[2], table[4] = '1L2', '0L2'
    assert len(table) == 38
    return [None if a == 'x' else (int(a[0]), 1 if a[1] == 'R' else -1, int(a[2:]))
            for a in table]

def pair(p, q):
    return 12, set(range(p+q+3)) - {p+1}

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))

def check(table, start, end, limit, exact=False):
    q, ones = start
    h = 0
    for t in range(1, limit+1):
        move = table[2*q+(h in ones)]
        assert move is not None
        w, d, q = move
        (ones.add if w else ones.discard)(h)
        h += d
        if q == end[0] and (not exact or t == limit) and {n-h for n in ones} == end[1]:
            return t
    raise AssertionError((end, limit))

if __name__ == '__main__':
    print('i,j,r,pairs,units,bootY_light,C53_to_C83_light,C113_to_C143_light')
    for i, j, r in product(range(2), range(2), range(4)):
        m = machine(i, j, r)
        for p, q in product(range(2, 14), repeat=2):
            end = pair(p+q, 2) if prime(p) and prime(q) else pair(p-1, q+1)
            check(m, pair(p, q), end, 30000)
        for q in range(2, 22):
            check(m, pair(1, q), (14, {-1} | set(range(1, q+2))), 2, True)
            assert m[28] is None
        samples = ['', '', '']
        if not j:
            t = machine(i, j, r, True)
            samples = [check(t, (13, set()), pair(2, 2), 22 if r == 0 else 20, True),
                       check(t, pair(5, 3), pair(8, 3), 3000),
                       check(t, pair(11, 3), pair(14, 3), 3000)]
        print(i, j, r, 144, 20, *samples, sep=',')
