#!/usr/bin/env python3
"""Coordinate-level cross-check. No Lean invocation, no macro transitions."""
from pathlib import Path
import re
root = Path(__file__).resolve().parent
code = (root/'table.txt').read_text().strip().split('_')
assert len(code) == 17 and all(len(r)==6 for r in code)
def decode(v):
    return None if v=="---" else (int(v[0]), 1 if v[1]=='R' else -1, ord(v[2])-65)
ops=[decode(v) for r in code for v in [r[:3],r[3:]]]
assert ops[28] is None and ops.count(None)==1
source = (root/'src/LatchCore.lean').read_text().split('def machine : Machine 17\n')[1].split('def code')[0]
rows = [r.strip() for r in source.splitlines() if r.strip().startswith('|')]
assert len(rows)==17
def lean(v):
    if v is None:return 'none'
    w,d,s=v
    return f'some ({str(bool(w)).lower()},{str(d>0).lower()},{s})'
for i,row in enumerate(rows):
    index=str(i) if i<16 else '_'
    assert row==f'| {index} => ({lean(ops[2*i])},{lean(ops[2*i+1])})'
print('All 34 slots agree with the Lean source.')

class Run:
    def __init__(self, ones, h=0, state=3):
        self.ones, self.h, self.state, self.t = set(ones), h, state, 0
        self.used = set()
    def seek(self,state,head,limit,want=None):
        s,h,t,w = self.state,self.h,self.t,self.ones
        while (s!=state or h!=head or (want is not None and w!=want)) and t<limit:
            j=2*s+(h in w)
            self.used.add(j)
            value,delta,s=ops[j]
            if value: w.add(h)
            else: w.discard(h)
            h+=delta
            t+=1
        self.state,self.h,self.t=s,h,t
        assert (s,h)==(state,head), (t,s,h)
    def check(self,want):
        assert self.ones==want,(self.t,self.state,self.h,sorted(self.ones),sorted(want))
    def one(self):
        h=self.h
        value,delta,self.state=ops[2*self.state+(h in self.ones)]
        if value: self.ones.add(h)
        else: self.ones.discard(h)
        self.h+=delta
        self.t+=1

def prime(n):
    return n>=2 and all(n%d for d in range(2,n))
def point(p,q,z):
    return {z,z+1,z+3,*range(z+p+4,z+p+q+5)}
def lane(n):
    z=-n-3
    r=Run({z,z+1,-5})
    r.seek(1,z+n,n*n+3*n-15,point(n-3,3,z))
    r.check(point(n-3,3,z))
    assert r.t==n*n+3*n-15
    return r

from itertools import product
for n in range(6,206,2): lane(n)
print('100 independent three-mark launches checked, even n from 6 through 204.')
z=-9
r=lane(6)
for n in range(6,100,2):
    for p in range(n-3,2,-1):
        q=n-p
        r.seek(1,z+p+3,r.t+3000000,point(p,q,z))
        r.check(point(p,q,z))
        if q==3 and n in (6,8,94,96,98): print('lane',n,'entry',r.t)
        if prime(p): break
    if not prime(q):
        assert (n,p,q)==(98,89,9)
        r.seek(14,z+p+2,r.t+3000000)
        r.check({z,z+1,*range(z+p+4,z+n+5)})
        print(f'initial O0 at step {r.t} on {p}+{q}, visited {len(r.used)} defined slots')
        assert len(r.used)==33 and ops[2*r.state+(r.h in r.ones)] is None
        break
    r.seek(3,z+n+5,r.t+3000000)
    r.check({z,z+1,z+p+3})
assert prime(79) and prime(19) and 79+19==98
assert all(prime(i) is False for i in range(90,96))
assert (n,p,q)==(98,89,9)
goal=(1,z+91,point(88,10,z))
hits={}
for op in ['---']+[''.join(bits) for bits in product('01','LR','ABCDEFGHIJKLMNOPQ')]:
    ops[28]=decode(op)
    a=Run(r.ones,r.h,r.state)
    for t in range(225):
        if (a.state,a.h,a.ones)==goal:
            hits[op]=t
            break
        if t==224 or ops[2*a.state+(a.h in a.ones)] is None:break
        a.one()
print('time to exact next candidate within 224 steps, all 69 O0 edits',hits)
assert hits=={'1LJ':186,'1LO':188}
for op in hits:
    ops[28]=decode(op)
    a=Run(r.ones,r.h,r.state)
    a.t=r.t
    for p in range(88,78,-1):
        q=98-p
        a.seek(1,z+p+3,a.t+3000000,point(p,q,z))
        a.check(point(p,q,z))
        if prime(p):
            assert (p,q) in ((83,15),(79,19))
            if not prime(q): a.seek(14,z+p+2,a.t+3000000)
    a.seek(3,z+103,a.t+3000000)
    a.check({z,z+1,z+82})
    hit=a.t
    a.seek(1,z+100,a.t+3000000,point(97,3,z))
    print(op,'reaches 79+19 at',hit,'then row 100 at',a.t)
print('No conclusions beyond 224 steps for the remaining edits.')
