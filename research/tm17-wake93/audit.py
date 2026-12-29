#!/usr/bin/env python3
"""Independent absolute-coordinate simulation of Twig16 and Wake17, one cell at a time."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
def encode(v):
    if v == 'none':
        return '---'
    b, d, q = v[6:-1].split(',')
    return str(int(b == 'true')) + ('R' if d == 'true' else 'L') + chr(65+int(q))


def parse(name, table, size, stop):
    rows = (ROOT/table).read_text().strip().split('_')
    assert len(rows) == size and all(len(row) == 6 for row in rows)
    core = (ROOT/'src'/name).read_text().split('def machine : Machine ')[1].split('\ndef ')[0]
    cells = re.findall(r'none|some \((?:true|false),(?:true|false),\d+\)', core)
    assert len(cells) == 2*size
    assert ''.join(map(encode, cells)) == ''.join(rows)
    ops = [None if s == '---' else (int(s[0]), 1 if s[1]=='R' else -1, ord(s[2])-65)
           for row in rows for s in (row[:3],row[3:])]
    assert [i for i, act in enumerate(ops) if act is None] == [stop]
    return ops


TWIG = parse('TwigCore.lean','table.txt',16,4)
WAKE = parse('WakeCore.lean','wake.txt',17,33)
assert all(u == v or u is None for u,v in zip(TWIG,WAKE))
print('66 slots agree with Lean. Wake17 preserves all 31 defined actions of Twig16.')

class Walk:
    def __init__(self, marks, wake=False):
        self.s, self.x, self.ones = 3 if wake else 14, 0, set(marks)
        self.ops = WAKE if wake else TWIG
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
            assert self.ops[slot] is not None, ('premature halt', self.t+i, x, h, sorted(w))
            b, step, s = self.ops[slot]
            if b:
                w.add(h)
            else:
                w.discard(h)
            h += step
        raise AssertionError((state,x,sorted(marks),self.t+i,s,h,sorted(w)))

    def halt(self):
        slot = 2*self.s + (self.x in self.ones)
        self.used.add(slot)
        assert self.ops[slot] is None


def prime(n):
    return n>=2 and all(n % j for j in range(2,n))


def boot(n):
    z = -n-2
    a = Walk({z})
    assert a.seek('C',z+1,set(range(z,1)),n+3) == n+3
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
        a.seek('C',z+1,fixed|set(range(z,z+u+3)),30_000_000)
    if u==1:
        when = a.t
        assert a.seek('C',z+6,fixed|{z,z+5},39) == when+39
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


def rows(a,z,p,q,length):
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
        if p+q in [8,10,12,28,30,32,60,94,96]:
            print(f'row {p+q:2}  pair {p:2}+{q:2}  entry {start:9}  accepted {found:9}')
        p,q = p+q-1,3
        rise += 1
    assert (p,q,count,left+rise)==(89,9,length,length-1)
    a.seek('C',z+92,{z,*range(z+91,z+103)})
    a.seek('C',z+101,{z,z+91,*range(z+100,z+104)})
    a.seek('C',z+106,{z,z+91,z+100,z+105},39)
    print(f'row 98  rejected 89+9 at entry {start}  greedy split 9=7+1+1  C0 at {a.t}')
    assert prime(79) and prime(19) and 79+19==98
    print(f'98 is represented by 79+19. Checked {count} points, {left} left rejections, {rise} rises.')


print('Twig16 from -29')
a,z = boot(27)
a.seek('D',z+30,{z,z+25,z+31})
rows(a,z,25,3,98)
a.halt()
assert len(a.used)==32

print('Wake17 from blank')
a = Walk([],True)
for k in range(200):
    marks = set(range(0,5*k,5))
    assert a.seek('D',5*k,marks,30)==45*k
    assert a.seek('B',5*k+5,marks|{5*k,5*k+2},15)==45*k+15
assert a.seek('D',1000,set(range(0,1000,5)),30)==9000
print('200 complete trials of 3, head at 1000 after 9000 steps.')
for k in range(80):
    base = set(range(0,5*k,5))
    b = Walk({5*k+2},True)
    assert b.seek('Q',5*k+2,base|{5*k,5*k+2})==45*k+2
    b.halt()
    a = Walk({5*k+11},True)
    assert a.seek('D',5*k+10,base|{5*k,5*k+5,5*k+11})==45*k+90
    assert a.seek('B',5*k+7,base|{5*k,5*k+2,*range(5*k+8,5*k+13)})==45*k+161
print('80 exact Q1 stops and 80 independent launches of row 8 checked.')
print('Wake17 from +11')
a = Walk({11},True)
rows(a,0,5,3,114)
t = a.t
for j in range(100):
    assert a.seek('D',110+5*j,{0,91,100,*range(105,110+5*j,5)}) == t+44+45*j
assert len(a.used|b.used)==34
print(f'Resumed the 45-step process at {t+44}, 100 checkpoints verified. Both tables fully covered.')

print('Wake17 from +11 and +107')
a = Walk({11,107},True)
a.seek('B',7,{0,2,*range(8,13),107},161)
assert a.t==161
a.seek('B',91,{0,2,*range(92,103),107},12_000_000)
assert a.t==11_317_561
a.seek('Q',107,{0,91,100,105,107})
a.halt()
assert a.t==t+1
print(f'The two-mark input stopped at {a.t}.')
