#!/usr/bin/env python3
"""Check all three additional tables using absolute positions on a sparse tape."""
from pathlib import Path
from math import isqrt
from functools import cache

def parse(txt):
    cells = [row[k:k+3] for row in txt.split('_') for k in (0,3)]
    assert len(cells)==34
    return [None if x=='---' else (int(x[0]), (1 if x[1]=='R' else -1), ord(x[2])-65)
            for x in cells]

tables={name:parse(txt) for name,txt in (row.split() for row in
        Path(__file__).with_name('branches.txt').read_text().splitlines())}
assert tables['direct'][8] is None and tables['sensor'][8] is None
assert tables['start'][8]==(1,1,16)
assert [k for k in range(34) if tables['sensor'][k]!=tables['start'][k]]==[8]

def prime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))
@cache
def test(n,dmax):
    cost=0
    for d in range(dmax,0,-1):
        t=n-d-1
        cost += d+3
        for i in range(t):
            b=d-1-i%d
            cost += 2*(i+1+(b-1 if b else d-1))+(7 if b else 9)
        if n%d==0:return cost+t+4,d-1
        cost+=n+2
    raise AssertionError
class Tape:
    def __init__(self,name,l):
        self.name=name
        self.moves=tables[name]
        self.l=l
        self.head=0
        self.state=16 if name=='direct' else 4
        self.cells=set()
        self.seen=set()
        self.t=0
    def run(self,count):
        h,s,cells,seen,moves=self.head,self.state,self.cells,self.seen,self.moves
        for _ in range(count):
            key=2*s+(h in cells)
            seen.add(key)
            w,d,s=moves[key]
            (cells.add if w else cells.discard)(h)
            h+=d
        self.head,self.state=h,s
        self.t+=count
    def check(self,s,h,x):
        assert (self.state,self.head,self.cells)==(s,h,x),(self.name,self.t,self.head,h,
                self.state,s,sorted(self.cells^x))
    def point(self,p,q):
        l=self.l
        self.check(1,l+p+1,{l,l+1,*range(l+p+2,l+p+q+3)})
    def gate(self,p,q,a,right=False):
        l=self.l
        self.check(3,(l+p+q+3 if right else l+p+1)-a,
                   {*range(l,l+p+1),*range(l+p+2,l+p+q+3)})
    def signal(self,p,q):
        l=self.l
        self.check(4,l+p+q+4,{*range(l,l+p+1),*range(l+p+2,l+p+q+4)})
    def stage(self):
        if self.name=='direct':
            self.run(166)
            return 3,3
        if self.name=='start':
            self.run(98)
        else:
            self.head=6
            self.state=1
            self.cells={0,1,7,8,9,10}
        return 5,3

def verify(name):
    direct=name=='direct'
    tape=Tape(name,-2 if direct else 0)
    p,q=tape.stage()
    cost=tape.t
    extra=0 if direct else 6
    skips=lifts=0
    while True:
        tape.point(p,q)
        i=tape.t
        v,a=test(p,p-1)
        tape.run(v)
        tape.gate(p,q,a)
        if not prime(p):
            tape.run(2*p+a+5+extra)
            p,q=p-1,q+1
            skips+=1
        else:
            v,a=test(q,q-1)
            tape.run(q+6+v)
            tape.gate(p,q,a,True)
            if not prime(q):break
            if direct:
                a=q-1
                tape.run(q+5)
            else:
                v,a=test(p+q,q-1)
                tape.run(2*q+6+v)
            tape.gate(p+q,2,a)
            tape.run(2*(p+q)+a+5+extra)
            lifts+=1
            p,q=p+q-1,3
        assert p+q<=98
    assert (p,q,skips,lifts)==(89,9,68,46 if direct else 45)
    print(name,'boot',cost,'updates',skips+lifts,'route',i-cost,'(89,9)',i,'D1',tape.t)
    if direct:
        tape.run(517)
        assert tape.state==5 and tape.head not in tape.cells and 8 not in tape.seen
        assert tape.moves[10]==(0,1,5)
        print(name,'F0',tape.t,'used',len(tape.seen))
    else:
        tape.run(a+1)
        tape.signal(p,q)
        print(name,'E0',tape.t)
        if name=='sensor':
            assert tape.moves[8] is None
            return
        v,a=test(p+q+2,q+1)
        tape.run(2*q+13+v)
        tape.gate(p+q+2,3,a)
        tape.run(2*(p+q+2)+a+11)
        tape.point(p+q+1,4)
        print(name,'(99,4)',tape.t)
for name in tables: verify(name)
