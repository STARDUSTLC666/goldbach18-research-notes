#!/usr/bin/env python3
"""Absolute-coordinate simulation and independent row checks, adapted from R90."""
from collections import Counter
from functools import cache
from math import isqrt
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Run without -O")
root = Path(__file__).resolve().parent
labels = 'ABCDEFGHIJKLMNOPQ'
choices = ['---'] + [w+d+s for w in '01' for d in 'LR' for s in labels]


def read(file):
    rows = (root/file).read_text().strip().split('_')
    assert len(rows) == 17 and all(len(x)==6 for x in rows)
    instructions = {s+str(b): row[3*b:3*b+3]
                    for s, row in zip(labels, rows) for b in (0, 1)}
    assert set(instructions.values()) <= set(choices)
    return instructions


launch, stop = read('weave.txt'), read('stop.txt')
assert stop == dict(launch, Q0='---')
source = (root/'src'/'WeaveCore.lean').read_text().split('def table (w : Wiring)')[1].split('def code')[0]
for row, (s, actions) in enumerate(zip(labels, source.splitlines()[1:])):
    got = actions.replace('w.edge', 'some (true,true,9)').replace('w.last', 'some (true,true,15)')
    moves = [('1' if b=='true' else '0') + ('R' if d=='true' else 'L') + labels[int(j)]
             for b,d,j in re.findall(r'some \((true|false),(true|false),(\d+)\)',got)]
    assert moves == [launch[s+'0'], launch[s+'1']]
assert row == 16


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
        if n%d==0:
            return cost+t+4
        cost+=n+2
    raise AssertionError(n)


def left(p):
    return 2*p+7+trial(p)


def both(p,q):
    return left(p)+5+q-1+trial(q)


def reject(p,q):
    if not prime(p):
        return left(p)+mark(p)+4
    assert not prime(q)
    return both(p,q)+mark(q)+q+6


def marks(p,q,base):
    return set(range(base,base+p+1)) | set(range(base+p+2,base+p+q+3))


class Run:
    def __init__(self, machine, state='D', head=0, cells=()):
        self.m = machine
        self.t = 0
        self.s = state
        self.h = head
        self.w = set(cells)
        self.lo = self.h
        self.hi = self.h

    def slot(self):
        return self.s + str(int(self.h in self.w))

    def advance(self,n=1):
        h,s,w,m = self.h,self.s,self.w,self.m
        low,high = self.lo,self.hi
        for _ in range(n):
            b,d,s = m[s+str(int(h in w))]
            assert b!='-'
            (w.add if b=='1' else w.discard)(h)
            h += 1 if d=='R' else -1
            low=min(low,h)
            high=max(high,h)
        self.h,self.s,self.lo,self.hi=h,s,low,high
        self.t+=n

    def pair(self,p,q,base):
        assert (self.s,self.h,self.w)==('P',base+p,marks(p,q,base))

    def configuration(self):
        return self.s,self.h,self.lo,self.hi,frozenset(self.w)


# Every configured row up to 48, all individual moves simulated.
def row(n):
    p,q=n-2,2
    a=Run(stop,'P',p,marks(p,q,0))
    a.pair(p,q,0)
    while not (prime(p) and prime(q)):
        assert p>=2
        a.advance(reject(p,q))
        p,q=p-1,q+1
        a.pair(p,q,0)
    assert p==max(v for v in range(2,n-1) if prime(v) and prime(n-v))
    a.advance(both(p,q))
    assert (a.slot(),a.h,a.w)==('D0',n+3,marks(p,q,0))
    a.advance(3)
    assert (a.slot(),a.h,a.w)==('Q0',n+6,marks(p,q,0)|{n+4})
    assert stop[a.slot()]=='---'
    return n,p,q,a.t


rows = [row(n) for n in range(4,49,2)]
print('Rows tested',len(rows),'range',rows[0][0],rows[-1][0])
for n,p,q,t in rows:
    if n in [4,6,10,12,24,32,48]:
        print('row',n,'first',p,q,'Q0 at',t)

a = Run(launch)
events = {960:(6,4),1063:(5,5),3012:(8,7),3199:(7,8),3712:(6,9),
          3815:(5,10),4266:(4,11),4317:(3,12),4842:(2,13)}
q0, seen = [], {}
for _ in range(10352):
    if a.t in events:
        p,q=events[a.t]
        a.pair(p,q,2)
        print('blank',a.t,'pair',p,q)
    if a.t in [1337,6514]:
        assert a.slot()=='D0' and a.h==max(a.w)+1
        print('blank',a.t,'D0 at',a.h)
    if a.slot()=='Q0':
        q0.append(a.t)
    if a.t==10351:
        assert a.slot()=='F0' and a.h==25 and max(a.w)==24
    seen.setdefault(a.slot(),a.t)
    a.advance()
assert len(seen)==34 and max(seen.values())==179
assert q0==[3,26,449,1340,6517]
print('first use of all 34 slots by',max(seen.values()))
print('all Q0 reads',*q0)
a.advance(1000)
assert a.slot()=='F0' and a.h==1026 and max(a.w)==24
print('F0 continues on fresh blanks from step 10351')

b=Run(stop)
b.advance(3)
assert stop[b.slot()]=='---'
b=Run(launch)
b.advance(960)
b.m=stop
b.advance(380)
assert b.t==1340 and stop[b.slot()]=='---'
print('switch after 960 moves reaches a missing Q0 at',b.t)


def hidden(machine, state):
    a=Run(machine,state)
    snap=None
    for i in range(14):
        assert not (a.s=='P' and (a.h in a.w or {a.h+1,a.h+2}<=a.w))
        assert not (a.s=='B' and a.h+2 in a.w)
        op=machine[a.slot()]
        if i<11 and op=='---':
            return 'stopped',i
        if i==11:
            snap=a.configuration()
            if op!='---' and a.h not in a.w and a.s not in 'BP' and op[2] not in 'BP':
                outward=(op[1]=='R' and a.h==a.hi) or (op[1]=='L' and a.h==a.lo)
                if outward and machine[op[2]+'0'][1:]==op[1]+a.s:
                    return 'sweep',11
        if i==13:
            assert a.configuration()==snap
            return 'cycle',11
        a.advance()
    raise AssertionError


cases = {(z,'---') for z in choices} | {('---',z) for z in choices}
counts,deadline=Counter(),0
for edge,last in sorted(cases):
    for s in labels:
        status,t=hidden(dict(launch,O0=edge,Q0=last),s)
        counts[status]+=1
        if status=='stopped':
            deadline=max(deadline,t+1)
print('one or two missing actions',len(cases),'tables',sum(counts.values()),'starts',
      sorted(counts.items()),'latest undefined result',deadline)
def findpair(edge,last,limit=1200):
    """Search only from D, with no exterior marks and the standard pair head."""
    m=dict(launch,O0=edge,Q0=last)
    s,h,w='D',0,set()
    for t in range(limit+1):
        bit=h in w
        if s=='P' and bit and h+1 not in w and h+2 in w and len(w)>=6:
            lo,hi=min(w),max(w)
            p,q=h-lo,hi-h-2
            if p>=2 and q>=2 and (p+q)%2==0 and len(w)==hi-lo:
                return t,p,q
        b,d,j=m[s+str(int(bit))]
        if b=='-':
            return
        if not bit and j==s and (d=='L' and h<=min(w,default=h) or
                                 d=='R' and h>=max(w,default=h)):
            return
        (w.add if b=='1' else w.discard)(h)
        h+=1 if d=='R' else -1
        s=j


hits=[]
for edge in choices:
    for last in choices:
        pair=findpair(edge,last)
        if pair is not None:
            hits.append((edge,last,*pair))
print('Bounded search over all',len(choices)**2,'wirings, D blank through step 1200')
print('standard P entries with even sum and both fields at least 2',len(hits))
for item in hits[:16]:
    print(*item)
assert ('1RJ','1RP',960,6,4) in hits
