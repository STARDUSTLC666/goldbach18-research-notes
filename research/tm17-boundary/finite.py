"""Finite-tape decider for Relay17. Bits are listed from left to right."""
from pathlib import Path
import argparse
import re

ROOT=Path(__file__).resolve().parent

def permute(q):
    return 1-q if q<2 else q

def parse(file):
    rows=(ROOT/file).read_text().strip().split('_')
    assert len(rows)==17
    def dec(a):
        if a=='---':return None
        assert re.fullmatch('[01][RL][A-Q]',a)
        return int(a[0]),1 if a[1]=='R' else -1,ord(a[2])-65
    return [(dec(a[:3]),dec(a[3:])) for a in rows]

M=parse('label.txt')
M0=parse('label0.txt')

def normalized():
    for q in range(17):
        for b in (0,1):
            a=M[q][b]
            g=M0[permute(q)][b]
            if a is None:assert g is None
            else:assert g==(a[0],a[1],permute(a[2]))

def verify_ray(q,h,m,n):
    # Finite independent spot check after exiting the declared window.
    marks={i for i in range(n+1) if (m>>i)&1}
    for _ in range(32):
        a=M[q][int(h in marks)]
        assert a is not None
        w,d,q=a
        (marks.add if w else marks.discard)(h)
        h+=d

def decide(n,q,h,m,verify=False):
    assert 0<=h<=n and 0<=q<17 and 0<=m<1<<(n+1)
    seen=set()
    bounced=False
    limit=17*(n+2)*2**(n+1)
    while True:
        t=len(seen)
        if h<0:
            assert h==-1 and q in (2,6,7,8,9,12,15)
            if verify:verify_ray(q,h,m,n)
            return ('west',t,bounced)
        if h>n and q!=5:
            assert h==n+1 and q in (0,1,3,4,8,10,11,13,14,16)
            if verify:verify_ray(q,h,m,n)
            return ('east',t,bounced)
        key=q,h,m
        if key in seen:return ('loop',t,bounced)
        assert t<limit
        seen.add(key)
        a=M[q][(m>>h)&1]
        if a is None:
            assert q==16 and (m>>h)&1
            return ('halt',t,bounced)
        if h>n:
            assert h==n+1 and q==5 and a==(0,-1,12)
            bounced=True
        w,d,q=a
        if w:m|=1<<h
        else:m&=~(1<<h)
        h+=d

def audit():
    normalized()
    print('N cases halt west east loop bounced longest_halt bound')
    for n in range(9):
        counts={kind:0 for kind in ['halt','west','east','loop']}
        bounced=best=0
        for q in range(17):
            for h in range(n+1):
                for m in range(1<<(n+1)):
                    kind,t,b=decide(n,q,h,m,verify=True)
                    counts[kind]+=1
                    bounced+=b
                    if kind=='halt':best=max(best,t)
        cases=17*(n+1)*2**(n+1)
        assert sum(counts.values())==cases
        print(n,cases,*counts.values(),bounced,best,17*(n+2)*2**(n+1))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    p=argparse.ArgumentParser()
    p.add_argument('bits',nargs='?',help='finite binary word surrounded by zeros')
    p.add_argument('--head',type=int,default=0,help='zero-based position within bits')
    p.add_argument('--state',type=int,default=0,help='state number, 0 through 16')
    p.add_argument('--normalized',action='store_true',help='use label0.txt numbering')
    p.add_argument('--audit',action='store_true',help='check all inputs up to nine cells')
    a=p.parse_args()
    if a.audit:audit()
    else:
        if not (a.bits and re.fullmatch('[01]+',a.bits) and
                0<=a.state<17 and 0<=a.head<len(a.bits)):
            p.error('a nonempty binary word, a valid state and a head inside the word are required')
        q=permute(a.state) if a.normalized else a.state
        n=len(a.bits)-1
        how,t,b=decide(n,q,a.head,int(a.bits[::-1],2))
        print('halts',how=='halt','reason',how,'steps to certificate',t,
              'used right bounce',b,'bound',17*(n+2)*2**(n+1))
