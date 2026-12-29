#!/usr/bin/env python3
"""Independent absolute-coordinate simulation of Nest17, one cell at a time."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
rows = (ROOT/'table.txt').read_text().strip().split('_')
assert len(rows) == 17 and all(len(row) == 6 for row in rows)
source = (ROOT/'src/NestCore.lean').read_text().split('def machine : Machine 17\n')[1].split('def code')[0]
cells = re.findall(r'none|some \((?:true|false),(?:true|false),\d+\)', source)
assert len(cells) == 34


def encode(v):
    if v == 'none':
        return '---'
    b, d, q = v[6:-1].split(',')
    return str(int(b == 'true')) + ('R' if d == 'true' else 'L') + chr(65+int(q))


assert ''.join(map(encode, cells)) == ''.join(rows)
OPS = [None if s == '---' else (int(s[0]), 1 if s[1]=='R' else -1, ord(s[2])-65)
       for row in rows for s in (row[:3],row[3:])]
assert [i for i, act in enumerate(OPS) if act is None] == [9]
print('All 34 slots agree with Lean. Only E1 is undefined.')


class Walk:
    def __init__(self, marks):
        self.s, self.x, self.ones = 14, 0, set(marks)
        self.t, self.used = 0, set()

    def seek(self, state, x, marks, limit=5_000_000):
        s, h, w = self.s, self.x, self.ones
        goal = ord(state)-65
        for i in range(limit+1):
            if s == goal and h == x and w == marks:
                self.t += i
                self.s, self.x = s, h
                return self.t
            slot = 2*s + (h in w)
            self.used.add(slot)
            assert OPS[slot] is not None, ('premature halt', self.t+i, x, h, sorted(w))
            b, step, s = OPS[slot]
            if b:
                w.add(h)
            else:
                w.discard(h)
            h += step
        raise AssertionError((state,x,sorted(marks),self.t+i,s,h,sorted(w)))

    def halt(self):
        slot = 2*self.s + (self.x in self.ones)
        self.used.add(slot)
        assert OPS[slot] is None


def prime(n):
    return n>=2 and all(n % j for j in range(2,n))


def boot(n):
    z = -n-2
    a = Walk({z})
    assert a.seek('D',z,set(range(z+1,1)),n+4) == n+4
    return a,z


def pair(a,z,p,q):
    h = z+p+2
    return a.seek('B',h,{z,z+2,*range(h+1,h+q+3)})


for j in range(1,205):
    boot(j)
a = Walk([])
for i in range(1,201):
    assert a.seek('O',-i,set(range(-i+1,1)),1)==i
print('204 one-mark launches and 200 blank drift steps checked.')

for n in [1,9,15,21,25,27,33,35,45,49,55,57,63,65,69,75,81,123]:
    a,z = boot(n)
    u, saved, fixed = n, [], set()
    while u>1 and not prime(u):
        p = max(x for x in range(3,u) if prime(x))
        u = u-p-1
        assert u>=1 and u%2==1
        saved.append(p)
        fixed.add(z)
        z += p+2
        a.seek('D',z,fixed|set(range(z+1,z+u+3)),30_000_000)
    if u==1:
        a.seek('E',z+2,fixed|{z,z+2,z+4},6)
        a.halt()
        print(f'n={n:3}  saved {saved}  remainder 1  stop {a.t}  marks {sorted(a.ones)}')
    else:
        p = saved[-1]
        h = z+u+2
        a.seek('D',h,fixed|{z,h+1})
        left = z-p-2
        h = left+p+u+1
        a.seek('B',h,(fixed-{left})|{left,left+2,*range(h+1,h+6)})
        print(f'n={n:3}  saved {saved}  remainder {u}  row {p+u+2}  time {a.t}')

a,z = boot(27)
assert a.seek('D',z+25,{z,*range(z+26,z+31)})>0
a.seek('D',z+30,{z,z+25,z+31})
p,q = 25,3
count, left, rise = 0,0,0
while True:
    start = pair(a,z,p,q)
    count += 1
    if not prime(p):
        p,q = p-1,q+1
        left += 1
        continue
    if not prime(q):
        break
    h = z+p+q+4
    found = a.seek('D',h,{z,z+p+2,h+1})
    if p+q in [28,30,32,60,94,96]:
        print(f'row {p+q:2}  pair {p:2}+{q:2}  entry {start:9}  accepted {found:9}')
    p,q = p+q-1,3
    rise += 1
assert (p,q,count,left+rise)==(89,9,98,97)
a.seek('D',z+91,{z,*range(z+92,z+103)})
a.seek('D',z+100,{z,z+91,*range(z+101,z+104)})
a.seek('E',z+102,{z,z+91,z+100,z+102,z+104},6)
a.halt()
print(f'row 98  rejected 89+9 at entry {start}  greedy split 9=7+1+1  stop {a.t}')
assert prime(79) and prime(19) and 79+19==98
assert len(a.used)==34
print(f'98 is represented by 79+19. Checked {count} points, {left} left rejections, {rise} rises, all 34 slots.')
