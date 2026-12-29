#!/usr/bin/env python3
"""Independent direct-coordinate checks for Jump17 and Jump16, with no external packages."""
from functools import cache
from math import isqrt
from pathlib import Path
import re

root = Path(__file__).resolve().parent
if not __debug__: raise RuntimeError("Use Python without -O")
lines = (root / 'tables.txt').read_text().splitlines()
small = (root / 'table16.txt').read_text().strip()
assert len(lines) == len(set(lines)) == 15

def read(word):
    rows = word.split('_')
    moves = []
    for row in rows:
        assert len(row) == 6
        for op in (row[:3],row[3:]):
            if op == '---':
                moves.append(None)
                continue
            assert re.fullmatch('[01][LR][A-Q]',op)
            st = ord(op[2])-65
            assert st<len(rows)
            moves.append((op[0]=='1',1 if op[1]=='R' else -1,st))
    return moves

def literal_moves(src, begin, end):
    text = (root/'src'/src).read_text().split(begin,1)[1].split(end,1)[0]
    return [(b=='true',1 if d=='true' else -1,int(s)) for b,d,s
            in re.findall(r'some \((true|false),(true|false),(\d+)\)',text)]

assert read(small) == read(lines[14])[:32] == literal_moves('JumpCompact.lean',
    'def table16 : Machine 16','def small')
assert len(read(small))==32 and all(read(small))

# Reconstruct the 15 tables from the earlier literal machine and the changed cells.
base = literal_moves('TurnCore.lean','def table : Machine 17','def code')
assert len(base)==34
qrow = ('0RD1RC','0RD1LC','0RD1LD','0RD1LK','0RJ1RC','0RJ1LC','0RJ1LD',
        '0RJ1LK','0RQ1LD','0RD1LQ','0RD1RO','0RJ1RO','0RD0RO','0RJ0RO','0RJ0RO')
def outer(j):
    return '---' if j<10 else '1LO' if j<12 else '1LC' if j<14 else '0RI'
def home(j):
    return 11 if j==8 else 9 if j in (0,1,2,3,9,10,12) else 7
def cross(j,p):
    if j in (0,4,14): return 6
    if j==9: return 2*p+8
    if j in (10,11): return 5
    if j in (12,13): return 7
    return 8
def width(j):
    return 2 if 10<=j<=13 else 1
for j,word in enumerate(lines):
    changes = {'C':'1RE1RC','E':'0LJ1LO','J':'0RI0LP','O':outer(j)+'1LJ',
               'P':('0LD' if j==14 else '0LQ')+'1LP', 'Q':qrow[j]}
    expected = base.copy()
    for letter,row in changes.items():
        i = 2*(ord(letter)-65)
        expected[i:i+2] = read('1RA1RA_'*16 + row)[-2:]
    assert read(word)==expected
print('tables checked against common source and six replaced rows, literal Jump16 checked')

def prime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))

def mark(n):
    return next(d-1 for d in reversed(range(1,n)) if n%d==0)

@cache
def trial(n):
    cost=0
    for d in reversed(range(1,n)):
        t=n-d-1
        cost+=d+3
        for i in range(t):
            b=d-1-i%d
            cost+=2*(i+1+(b-1 if b else d-1))+(7 if b else 9)
        if n%d==0: return cost+t+4
        cost+=n+2
    raise AssertionError(n)

def ones(p,q):
    return {*range(1,p+2),*range(p+3,p+q+4)}

def point(p,q):
    return 'B',p+2,{1,2,*range(p+3,p+q+4)}

def pair(p,q):
    return 'P',p+1,ones(p,q)

class Tape:
    def __init__(self,moves,letter,h,cells):
        self.moves=moves
        self.s=ord(letter)-65
        self.h=h
        self.cells=set(cells)
        self.steps=0
    def op(self):
        return self.moves[2*self.s+(self.h in self.cells)]
    def run(self,t):
        s,h,cells,m=self.s,self.h,self.cells,self.moves
        for _ in range(t):
            b,d,s=m[2*s+(h in cells)]
            (cells.add if b else cells.discard)(h)
            h+=d
        self.s,self.h=s,h
        self.steps+=t
    def test(self,letter,h,cells):
        assert (self.s,self.h,self.cells)==(ord(letter)-65,h,cells),(
            self.steps,chr(self.s+65),self.h,sorted(self.cells),letter,h,sorted(cells))

def row(j,moves,n):
    p,q=n-3,3
    t=Tape(moves,*pair(p,q))
    left=right=0
    while p>=2:
        t.test(*pair(p,q))
        t.run(2*p+home(j))
        t.test(*point(p,q))
        t.run(trial(p))
        t.test('D',p+2-mark(p),ones(p,q))
        if not prime(p):
            t.run(mark(p)+4)
            left+=1
            p,q=p-1,q+1
            continue
        t.run(q+6+trial(q))
        t.test('D',n+4-mark(q),ones(p,q))
        if not prime(q):
            t.run(mark(q)+3+(q+1)+cross(j,p))
            right+=1
            p,q=p-width(j),q+width(j)
            continue
        t.run(1)
        t.test('O',n+5,ones(p,q))
        assert (t.op() is None)==(j<10)
        assert p==max(a for a in range(2,n) if prime(a) and prime(n-a))
        return p,q,left,right,t.steps
    raise AssertionError((j,n))

def right_arbitrary(j,moves):
    for p,q in ((2,4),(3,9),(5,6),(89,9),(113,21)):
        for a in range(1,q+1):
            t=Tape(moves,'D',p+q+4-a,ones(p,q))
            t.run(a+3+q+1+cross(j,p))
            t.test(*pair(p-width(j),q+width(j)))

def boundary(j,moves,n):
    m=n+2
    t=Tape(moves,*pair(1,n-1))
    t.run(home(j)+9+n+3)
    t.test('P',m+1,set(range(1,m+2)))
    period=2*m+home(j)+trial(m)+mark(m)+3
    t.run(period)
    t.test('P',m+1,set(range(1,m+2)))
    return period

def blank(moves,letter):
    t=Tape(moves,letter,0,set())
    lo=hi=0
    for i in range(14):
        assert not (t.s==1 and t.h+1 in t.cells)
        if t.op() is None: return 'halt',i
        _,d,s=t.op()
        if t.s==s and t.h not in t.cells and (t.h==lo if d<0 else t.h==hi):
            return 'drift',i
        t.run(1)
        lo=min(lo,t.h)
        hi=max(hi,t.h)
    raise AssertionError(letter)

outcomes=[]
for j,word in enumerate(lines):
    m=read(word)
    outcomes.extend(blank(m,s) for s in 'ABCDEFGHIJKLMNOPQ')
    right_arbitrary(j,m)
    for n in range(6,32,2):
        row(j,m,n)
        cycle=boundary(j,m,n)
    p,q,l,r,t=row(j,m,98)
    assert (p,q)==(79,19) and r>0
    print(f'j={j:2d} width={width(j)} n=98 answer={p}+{q} left_fail={l} right_fail={r} steps={t} period(n=30)={cycle}')
assert len(outcomes)==255
for k in ('halt','drift'):
    values=[t for c,t in outcomes if c==k]
    print(f'blank {k} cases={len(values)} maximum={max(values)}')
for j,t1,t2,t3 in ((12,236,568,2309),(13,230,556,2285)):
    t=Tape(read(lines[j]),*point(3,3))
    t.run(t1)
    t.test(*point(5,3))
    t.run(t2-t1)
    t.test(*point(7,3))
    t.run(t3-t2)
    cells={*range(1,5),*range(6,12),*range(13,17),18,19}
    t.test('F',20,cells)
    t.run(10000)
    t.test('F',10020,cells)
    print(f'j={j} passes n=8 at {t1} and n=10 at {t2}, drift at {t3}')
print('all direct checks passed')
