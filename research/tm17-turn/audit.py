#!/usr/bin/env python3
"""Direct simulation on an initially blank two-way tape, state C."""
from pathlib import Path
from math import isqrt
from functools import cache
import re
table = Path(__file__).with_name('table.txt').read_text().strip()
rows=table.split('_')
assert len(rows)==17 and all(len(row)==6 for row in rows)
moves=[(int(op[0]),1 if op[1]=='R' else -1,ord(op[2])-65)
       for row in rows for op in [row[:3],row[3:]]]
assert all(s in range(17) for _,_,s in moves)
source = Path(__file__).with_name('src').joinpath('TurnCore.lean').read_text()
rows_lean=source.split('def table : Machine 17')[1].split('def code')[0]
triples=re.findall(r'some \((true|false),(true|false),(\d+)\)', rows_lean)
assert moves==[(int(b=='true'),1 if d=='true' else -1,int(k)) for b,d,k in triples]
normal=rows.copy()
normal[0],normal[2]=normal[2],normal[0]
norm_table=Path(__file__).with_name('normalized.txt').read_text().strip()
assert norm_table=='_'.join(normal).translate(str.maketrans('AC','CA'))
def prime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))
def mark(n):
    return next(k-1 for k in reversed(range(1,n)) if n%k==0)
@cache
def trial(n):
    cost=0
    for d in reversed(range(1,n)):
        t=n-d-1
        cost += d+3
        for i in range(t):
            b=d-1-i%d
            cost += 2*(i+1+(b-1 if b else d-1))+(7 if b else 9)
        if n%d==0:
            return cost+t+4
        cost+=n+2
    raise AssertionError
def turning(p):
    return 2*p+mark(p)+5
class Tape:
    def __init__(self):
        self.head=0
        self.state=2
        self.cells=set()
        self.steps=0
        self.used=set()
    def run(self,count):
        h,s,t,u=self.head,self.state,self.cells,self.used
        for _ in range(count):
            key=2*s+(h in t)
            u.add(key)
            b,dx,s=moves[key]
            (t.add if b else t.discard)(h)
            h+=dx
        self.head,self.state=h,s
        self.steps+=count
    def test(self,state,pos,cells):
        assert ord(state)-65==self.state and pos==self.head and set(cells)==self.cells, (
            self.steps,self.head,self.state,sorted(self.cells),state,pos,sorted(cells))
    def point(self,p,q):
        self.test('B',p-3,{-4,-3,*range(p-2,p+q-1)})
    def gate(self,p,q,a,right=False):
        self.test('D',(p+q-1 if right else p-3)-a,
                  {*range(-4,p-3),*range(p-2,p+q-1)})
exposure=Tape()
for _ in range(175):
    exposure.run(1)
assert set(range(34))-exposure.used=={10}
exposure.run(1)
assert len(exposure.used)==34
print('tables match Lean and exchange of A and C, F0 first read at 175')
t=Tape()
t.run(54)
p=q=3
t.point(p,q)
print(f'boot steps={t.steps} p={p} q={q}')
skips=lifts=0
while True:
    t.point(p,q)
    i=t.steps
    t.run(trial(p))
    t.gate(p,q,mark(p))
    if not prime(p):
        t.run(turning(p))
        p,q=p-1,q+1
        skips+=1
    else:
        t.run(7+q-1+trial(q))
        t.gate(p,q,mark(q),True)
        if not prime(q):
            print(f'right failure n={p+q} p={p} q={q} start={i} gate={t.steps}')
            break
        t.run(q+7)
        t.gate(p+q,2,q-1)
        t.run(2*(p+q)+q-1+5)
        print(f'lift n={p+q} p={p} q={q} start={i} end={t.steps}')
        lifts+=1
        p,q=p+q-1,3
    assert p+q<=100
assert (p,q,i,t.steps,skips,lifts)==(89,9,11101838,11508913,68,46)
assert next(j for j in range(3,98) if prime(j) and prime(98-j))==19
t.run(turning(9)+trial(8)+turning(8)+trial(7))
t.test('D',95,{*range(-4,86),*range(87,95),96,97})
t.run(5)
t.test('F',98,{*range(-4,86),*range(87,95),96,97})
print(f'F0 drift start={t.steps} head={t.head} transitions used={len(t.used)}')
assert moves[10]==(0,1,5) and t.steps==11509430 and len(t.used)==34
t.run(100000)
t.test('F',100098,{*range(-4,86),*range(87,95),96,97})
print(f'skips={skips} lifts={lifts} candidates={skips+lifts+1} elapsed={t.steps}')
