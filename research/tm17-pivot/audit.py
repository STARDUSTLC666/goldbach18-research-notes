#!/usr/bin/env python3
"""Coordinate-level cross-check. No Lean invocation, no macro transitions."""
from pathlib import Path
import re
root = Path(__file__).resolve().parent
code = (root/'table.txt').read_text().strip().split('_')
assert len(code) == 17 and all(len(r)==6 for r in code)
ops = [(int(v[0]), 1 if v[1]=='R' else -1, ord(v[2])-65)
       for r in code for v in [r[:3], r[3:]]]
source = (root/'src/PivotCore.lean').read_text().split('def machine : Machine 17\n')[1].split('def code')[0]
pairs = re.findall(r'\| (\d+|_) => \(some \((true|false),(true|false),(\d+)\),some \((true|false),(true|false),(\d+)\)\)', source)
assert len(pairs)==17
for i, row in enumerate(pairs):
    assert row[0]==(str(i) if i<16 else '_')
    for b in (0,1):
        w,d,q=row[1+3*b:4+3*b]
        assert ops[2*i+b]==(int(w=='true'),1 if d=='true' else -1,int(q))
print('All 34 actions agree with the Lean source.')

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

for n in range(6,206,2): lane(n)
print('100 independent three-mark launches checked, even n from 6 through 204.')
z=-9
r=lane(6)
pairs=0
right_bad=0
for n in range(6,102,2):
    start=r.t
    for p in range(n-3,1,-1):
        q=n-p
        if not (p==3 and n==6):
            r.seek(1,z+p+3,r.t+3000000,point(p,q,z))
        if q==3: start=r.t
        r.check(point(p,q,z))
        pairs+=1
        if prime(p) and prime(q): break
        if prime(p): right_bad+=1
    else: raise AssertionError(n)
    r.seek(3,z+n+5,r.t+3000000)
    r.check({z,z+1,z+p+3})
    assert {i-r.h for i in r.ones}=={-n-5,-n-4,-q-2}
    if n<16 or n in (24,98,100):
        print(f'n={n:3}  entry {start:9}  first hit {p:3}+{q:2}  D {r.t:9}  marks {sorted(i-r.h for i in r.ones)}')
    for _ in range(4): r.one()
    assert (r.state,r.h)==(1,z+n+3)
    r.check({z,z+1,z+p+3,*range(z+n+4,z+n+7)})
assert len(r.used)==34
print('Consecutive growth from 6 through 100, pairs',pairs,'right composites',right_bad,'all 34 slots visited.')
n=11
r=Run(point(n-3,3,z),z+n,1)
for p in range(n-3,0,-1):
    r.seek(1,z+p+3,r.t+5000,point(p,n-p,z))
    r.check(point(p,n-p,z))
t=r.t
for _ in range(16):
    r.one()
    assert (r.state,r.h)==(12,z+3)
    r.one()
    assert (r.state,r.h)==(1,z+4)
    r.check(point(1,n-1,z))
print('Independent odd row 11 reaches B/M cycle at',t)
r=Run(set())
for _ in range(6): r.one()
for i in range(100):
    assert (r.h,r.state)==(-4-i,6)
    r.check({-3,-1,0,1})
    r.one()
print('Blank trajectory agrees with left drift for 100 checkpoints.')
