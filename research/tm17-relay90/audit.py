#!/usr/bin/env python3
"""Direct two-way tape runs of Relay17. Does not read Lean proof results."""
from pathlib import Path
from functools import cache
from math import isqrt
import re

if not __debug__:
    raise RuntimeError("Use Python without -O")
root=Path(__file__).resolve().parent
rows=(root/'table.txt').read_text().strip().split('_')
assert len(rows)==17
assert all(re.fullmatch(r'(?:[01][LR][A-Q]){2}',r) for r in rows)
moves=[(op[0]=='1',1 if op[1]=='R' else -1,ord(op[2])-65)
       for r in rows for op in (r[:3],r[3:])]
source=(root/'src'/'RelayCore.lean').read_text().split('def table : Machine 17')[1].split('def code')[0]
assert moves==[(b=='true',1 if d=='true' else -1,int(j)) for b,d,j in
              re.findall(r'some \((true|false),(true|false),(\d+)\)',source)]

@cache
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

def left(p): return 2*p+7+trial(p)
def both(p,q): return left(p)+5+q-1+trial(q)
def reject(p,q):
    if not prime(p): return left(p)+mark(p)+7
    assert not prime(q)
    return both(p,q)+mark(q)+q+9
def field(*args):
    w=set()
    x=1
    for a in args:
        w.update(range(x,x+a+1))
        x+=a+2
    return w
def pair(p,*args): return 'P',p+1,field(p,*args)
def single(n): return 'P',0,field(n)

class Tape:
    def __init__(self,s,h,w):
        self.s=ord(s)-65
        self.h=h
        self.w=w.copy()
        self.t=0
    def run(self,k):
        s,h,w=self.s,self.h,self.w
        for _ in range(k):
            b,d,s=moves[2*s+(h in w)]
            (w.add if b else w.discard)(h)
            h+=d
        self.s,self.h=s,h
        self.t+=k
    def test(self,s,h,w):
        assert (ord(s)-65,h,w)==(self.s,self.h,self.w),(
            self.t,chr(65+self.s),self.h,sorted(self.w),s,h,sorted(w))

def advance(t,p,q):
    assert prime(p) and prime(q) and min(p,q)>=3
    t.test(*pair(p,q))
    t.run(both(p,q))
    t.test('D',p+q+4,field(p,q))
    t.run(4+q+5)
    x,m,z=p-2,q+1,1
    t.test(*pair(x,m,z))
    while x>1:
        assert m>=4 and m%2==0
        if prime(x):
            t.run(both(x,m)+mark(m)+2+5+(m-1)+5)
            z+=2
        else:
            t.run(left(x)+mark(x)+7)
            m+=2
        x-=2
        t.test(*pair(x,m,z))
    t.run(16+m+1+2+5)
    a,b=m+1,z+2
    c=sum(prime(r) for r in range(3,p,2))
    assert (a,b)==(p+q-1-2*c,3+2*c)
    assert a+b==p+q+2
    t.test(*pair(a,b))
    return a,b

def blank(s):
    t=Tape(s,0,set())
    for i in range(7):
        assert not (t.s==1 and t.h+1 in t.w)
        if t.h not in t.w:
            _,d,n=moves[2*t.s]
            if n==t.s and all((k-t.h)*d<0 for k in t.w):
                return f'{s}→{chr(t.s+65)}@{i}'
        t.run(1)
    raise AssertionError(s)
print('blank',*(blank(s) for s in 'ABCDEFGHIJKLMNOPQ'))

source=(root/'src'/'RelayRigid.lean').read_text().split('def sample')[1].split('def recorded')[0]
samples=[(int(i),int(j)) for i,j in re.findall(r'\((\d+), (-?\d+)\)',source)]
assert len(samples)==34
t=Tape(*pair(3,3))
seen={}
for i in range(4142):
    k=2*t.s+int(t.h not in t.w)
    if k not in seen:
        first,j=samples[k]
        assert i==first and j not in (-1,1)
        assert ((t.h+j-1 in t.w)!=(t.h+j+1 in t.w))
        seen[k]=i
    t.run(1)
assert len(seen)==34 and seen[9]==4141
print('all 34 actions identified, final new action E0 at t=4141')

for q in range(1,37,2):
    m=q+3
    t=Tape(*pair(1,q))
    t.run(16+q+1+4+q+3)
    t.test(*single(m))
    period=7+(m-1)+trial(m)+mark(m)+4+m
    t.run(period)
    t.test(*single(m))
print('single-block cycles checked for 18 boundary inputs')

for p in (3,5,7,11,13,17,19,23,31,43):
    q=3
    t=Tape(*pair(p,q))
    a,b=advance(t,p,q)
    print(f'advance {p}+{q} → {a}+{b} steps={t.t}')

t=Tape(*pair(3,3))
p=q=3
fl=fr=0
for n in range(6,80,2):
    assert p+q==n
    x,y=p,q
    while not (prime(p) and prime(q)):
        assert p>=3
        t.run(reject(p,q))
        if prime(p): fr+=1
        else: fl+=1
        p,q=p-2,q+2
        t.test(*pair(p,q))
    assert p==max(i for i in range(2,x+1) if prime(i) and prime(n-i))
    i,j=p,q
    p,q=advance(t,i,j)
    print(f'n={n} start={x}+{y} hit={i}+{j} next={p}+{q} t={t.t}')
assert fl and fr
print(f'continuous run left failures={fl} right failures={fr} steps={t.t}')

# Main result. Check the real A start with the physical origin at zero.
t=Tape('A',0,{9,10})
t.run(399)
t.test('P',7,{*range(8),*range(9,13)})
print('A, marks {9,10} reached P at 7 with 7+3 after', t.t)
# Translate the entire tape and head together to the one-based convention
# of pair(). This changes no relative configuration or transition.
t.h+=1
t.w={z+1 for z in t.w}
p,q=7,3
left_count=right_count=0
for n in range(10,102,2):
    assert n==p+q
    t.test(*pair(p,q))
    cut=p
    while not (prime(p) and prime(q)):
        assert p>=3 and p%2==1
        if prime(p): right_count+=1
        else: left_count+=1
        t.run(reject(p,q))
        p,q=p-2,q+2
        t.test(*pair(p,q))
    assert p==max(a for a in range(3,cut+1,2) if prime(a) and prime(n-a))
    a,b=advance(t,p,q)
    print(f'two n={n} start={cut}+{n-cut} hit={p}+{q} next={a}+{b} t={t.t}')
    p,q=a,b
assert left_count and right_count
print(f'two-mark run left failures={left_count} right failures={right_count} steps={t.t}')
