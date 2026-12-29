"""Independent bit-by-bit replay for Spool17. Python 3.9+, no network or libraries."""
from math import isqrt
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
WORD = (ROOT / 'table.txt').read_text().strip()
T = {}
for i, line in enumerate(WORD.split('_')):
    assert len(line) == 6
    for b in (0, 1):
        a = line[b*3:b*3+3]
        assert re.fullmatch(r'[01][LR][A-Q]|---', a)
        T[i, b] = None if a == '---' else (int(a[0]), 1 if a[1] == 'R' else -1, ord(a[2])-65)
assert len(T) == 34 and [k for k, v in T.items() if v is None] == [(9, 0)]

# The counted machine in SpoolCore uses (write, right, state).
lean_rows = re.findall(r'^  \| ([\d_]+) => \((.*)\)$',
                       (ROOT / 'src/SpoolCore.lean').read_text(), re.MULTILINE)
assert len(lean_rows) == 17
for i, (label, body) in enumerate(lean_rows):
    assert label == ('_' if i == 16 else str(i))
    values = []
    for b in (0, 1):
        action = T[i,b]
        if action is None:
            values.append('none')
        else:
            w, d, s = action
            values.append(f'some ({str(bool(w)).lower()},{str(d>0).lower()},{s})')
    assert body == ','.join(values)

class TM:
    def __init__(self, marks=(), s=0):
        self.ones, self.s, self.h, self.time = set(marks), s, 0, 0
    def step(self):
        h = self.h
        action = T[self.s, h in self.ones]
        if action is None:
            return False
        w, d, self.s = action
        if w:
            self.ones.add(h)
        else:
            self.ones.discard(h)
        self.h += d
        self.time += 1
        return True
    def advance(self, count):
        for _ in range(count):
            assert self.step()
    def next_pair(self):
        assert self.step()
        while self.s != 16 or self.h not in self.ones or self.h+1 in self.ones:
            assert self.time < 12000000 and self.step()

def prime(n):
    return n > 1 and all(n % j for j in range(2, isqrt(n)+1))

def pair_check(m, left, stack, p, q):
    w = set()
    loc = left
    for value in stack+[p, q]:
        w.update(range(loc, loc+value+1))
        loc += value+2
    assert (m.s, m.h, m.ones) == (16, loc-q-4, w)

def good(n):
    left = 3-n
    m = TM([left, 2])
    m.advance(2*n+9)
    stack, events = [], []
    p, q, loops, checks, right_fails = n-2, 2, [], 0, 0
    while True:
        pair_check(m, left, stack, p, q)
        if q == 2 and p >= 2:
            events.append((p+2, m.time))
        if (p, q) == (2,2):
            loops.append((m.time, m.h))
            if len(loops) == 3:
                assert loops[2] == (loops[0][0]+622, loops[0][1]+18)
                assert loops[1] == (loops[0][0]+311, loops[0][1]+9)
                break
        checks += 1
        if p == 1:
            assert q == 2
            p, q = 4, 2
        elif prime(p) and prime(q):
            stack.append(p)
            p, q = q-1, 2
        else:
            right_fails += int(prime(p))
            p, q = p-1, q+1
        m.next_pair()
    print(f'n={n}  row starts (sum, step)={events}  moves between pairs={checks}  right-composite={right_fails}')

def failed(n, expected):
    left = 3-n
    m = TM([left, 2])
    m.advance(2*n+9)
    for q in range(2, n):
        p = n-q
        pair_check(m, left, [], p, q)
        assert not (prime(p) and prime(q))
        if p > 1:
            m.next_pair()
    assert not prime(n+2)
    while m.step():
        assert m.time <= expected
    assert (m.time, m.s, m.h) == (expected, 9, left-2)
    assert m.ones == set(range(left-1, left+n+3))
    print(f'n={n}  stop at step {m.time}  J0 at {m.h}  ones={len(m.ones)}')

print('Spool17 actions agree with SpoolCore.lean')
for n in (4, 6, 8, 12, 18, 38, 98):
    good(n)
for n,t in ((23,38308),(37,211206)):
    failed(n,t)
all_stops = {}
for i in range(17):
    m = TM(s=i)
    while m.time < 512 and m.step():
        pass
    if m.time < 512:
        all_stops[chr(65+i)] = m.time
assert all_stops == dict(D=9, J=0, O=8, P=1, Q=9)
print('Blank, halts through step 511',all_stops)
for d in range(-100,101):
    m = TM([d])
    m.advance(512)
    assert (m.s, m.h) == ((13, 512+2*d-2) if d <= 0 else (0, -512))
print('Single marks at -100 through 100, drift confirmed at step 512')
