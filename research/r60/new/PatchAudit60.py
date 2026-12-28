"""Cross-check the finite C++ output and the Lean list on an unbounded tape.
Supply IgnitePatch60's stdout on stdin. Use python3 -B, with assertions on.
"""
from math import isqrt
from pathlib import Path
from collections import Counter
import re
import sys
from BootVerify60 import TABLE

def encode(a):
    return -1 if a == '---' else (ord(a[2])-65)*4+2*(a[1]=='R')+int(a[0])
def pair(p,q):
    return 14,0,(2**(p+1)-1) + ((2**(q+1)-1) << (p+2))
def run(r,x,n):
    # Both stacks have their nearest bit at the low end. T includes the head.
    s,L,T=x
    yield x
    for _ in range(n):
        a=r[2*s+(T&1)]
        if a<0:return
        s=a//4
        if a&2:L,T=2*L+(a&1),T//2
        else:L,T=L//2,2*((T&~1)+(a&1))+(L&1)
        yield s,L,T
def prime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))
def quiet(p,q):
    return not any(prime(j) and prime(p+q-j) for j in range(2,p+1))
def exact(r,x,n):
    seq=list(run(r,x,n))
    assert len(seq)==n+1
    return seq[-1]
def proof(r,kind,p,q,n,*w):
    assert p>=1 and q>=2 and quiet(p,q)
    s,L,T=exact(r,pair(p,q),n)
    if kind=='stop':
        i,=w
        assert r[2*s+(T&1)]==-1
        val=(L>>(-i-1) if i<0 else T>>i)&1
        assert s!=0 or val!=(i==-1 or 1<=i<=p+q)
        return 'halt'
    a,b,m=w
    assert a>=1 and b>=2 and (s,L,T)==exact(r,pair(a,b),m)
    if (p,q)==(a,b):
        assert n!=m
        return 'repeat'
    assert p+q<a+b or (p+q-a-b)%2 or (p+q==a+b and not quiet(a,b))
    return 'collision'
def panel(r):
    for n in range(2,25):
        for p,q in [(n,i) for i in range(2,n+1)]+[(i,n) for i in range(2,n)]:
            target=pair(p+q,2) if prime(p) and prime(q) else pair(p-1,q+1)
            if target not in run(r,pair(p,q),800):return False
    return True

def main():
    assert __debug__
    src=Path(__file__).with_name('PatchList60.lean').read_text()
    certs={}
    for st,kind,w in re.findall(r'⟨([0-9,]+)⟩,\.(meet|stop) (.+)',src):
        code=tuple(map(int,st.split(',')))
        assert code not in certs
        certs[code]=(kind,*map(int,re.findall(r'-?\d+',w)))
    assert len(certs)==86
    counts=Counter()
    for line in sys.stdin:
        if not line.startswith('start='):
            assert line.strip()=='boards=703428 unit=557393 growth=285449 boot=86'
            continue
        st,*moves=line.split()
        r=list(map(int,moves))
        assert len(r)==36
        start=int(st[6:])
        j,=[i for i,z in enumerate(r[:34]) if z>=68]
        code=j,r[j]+1,r[34]+1,r[35]+1
        orig=list(map(encode,TABLE))
        orig[j]=r[j]
        assert orig==r[:34] and r[0]==-1
        assert pair(2,2) in run(r,(start,0,0),128)
        assert (0,1,14) in run(r,pair(1,2),64)
        assert pair(4,2) in run(r,pair(2,2),128)
        result=proof(r,*certs.pop(code))
        counts[result]+=1
        if panel(r):
            counts['panel']+=1
            assert j==2 and exact(r,pair(2,25),174)==pair(27,2)
            assert exact(r,(5,0,0),31)==pair(2,2)
            print('through 24 at cap 800, wrong merge at 174, code',code)
    assert not certs
    for key in sorted(counts):print(key,counts[key])
if __name__=='__main__':
    main()
