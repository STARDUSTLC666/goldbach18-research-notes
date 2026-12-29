"""Independent bit-by-bit replay for Rung17. Python 3.9+, no network or libraries."""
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

# The counted machine in RungCore uses (write, right, state).
lean_rows = re.findall(r'^  \| ([\d_]+) => \((.*)\)$',
                       (ROOT / 'src/RungCore.lean').read_text(), re.MULTILINE)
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

def prime(n):
    return n>=2 and all(n%d for d in range(2, isqrt(n)+1))

def play(n):
    from timing import arithmetic
    assert n%2==0 and n>=6 and prime(n-3)
    predict, last,counts,rows=arithmetic(n)
    assert predict<15000000
    m=TM([n-2,n,n+2])
    p,q=n-3,3
    got=[1,0,0]
    samples=[]
    first=True
    after=False
    while True:
        if m.s==16 and m.h in m.ones and m.h+1 not in m.ones:
            raw=set(range(p+1))|set(range(p+2,p+q+3))
            if first:
                raw.remove(n+1)
                first=False
            assert (m.h,m.ones)==(p,raw)
            if after:
                assert m.time==rows[len(samples)][-1]
                samples.append((p+q-2,p+1,q-3,m.time))
                after=False
            if p>1:
                if not prime(p):
                    got[0]+=1
                elif not prime(q):
                    got[1]+=1
                else:
                    got[2]+=1
                    after=True
                p,q=p-1,q+(3 if after else 1)
        if not m.step():
            break
        assert m.time<=predict
    assert samples==rows and got==counts
    assert (m.time,m.s,m.h,p,p+q)==(predict,9,-2,1,last)
    assert m.ones==set(range(-1,last+3))
    print(f'n={n}, J0 at {m.time}, exhausted row {last}, left/right/rise counts {got}')
    if n in (10,76):
        print('  sum, p, q and next-row tick',samples)

print('Rung17 actions agree with RungCore.lean')
m=TM()
m.advance(500)
assert (m.ones,m.h,m.s)==({0,1},500,13)
print('Blank at tick 500, N reading zero at 500 with ones at 0 and 1')
for n in (6,8,10,14,16,20,22,26,32,34,40,44,46,50,56,62,76):
    play(n)
