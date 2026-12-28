"""Actual tape checks for 256 stages and separate arithmetic samples."""
from pathlib import Path
from runpy import run_path
from math import factorial, isqrt

if not __debug__:
    raise RuntimeError("Enable assertions")
tm=run_path(str(Path(__file__).resolve().parents[1]/'tm17'/'audit.py'))

def chosen(n):
    x=2*n+1
    q=2 if not n else 5 if x>3 and x%3==0 else 3
    return 2*n+4-q,q

def replay(v,N):
    trace=tm['traj'](tm['literal']('Wheel68',v),'A',set(),20*(N+5)**2)
    clock=17
    def reach(p,q):
        for i,s,h,tape in trace:
            if i==clock:
                assert s=='I' and {z-h for z in tape}==tm['pair'](p,q)
                return
        raise AssertionError(clock)
    errors=[]
    for n in range(N):
        p,q=chosen(n)
        for b in range(2,q):
            reach(p+q-b,b)
            clock+=2*(p+q)+7
        reach(p,q)
        if tm['factor'](p)!=p:
            errors.append(n)
            if n==12:
                assert (p,q,clock)==(25,3,1283)
        clock+=2*(p+q)+13
    reach(2*N+2,2)
    assert errors[0]==12
    print('table',v,'stages',N,'ticks',clock,'wrong',len(errors),'first',errors[0])

def samples(N):
    a=bytearray([1])*(2*N+6)
    a[0:2]=bytes(2)
    for i in range(2,isqrt(len(a)-1)+1):
        if a[i]:
            a[i*i::i]=bytes((len(a)-1-i*i)//i+1)
    good=run=longest=0
    for n in range(N):
        p,q=chosen(n)
        assert a[q]
        good+=a[p]
        run=0 if a[p] else run+1
        longest=max(run,longest)
        if n+1 in (100,1000,10000,100000,1000000):
            print('rows',n+1,'correct',good,'wrong',n+1-good,'longest wrong streak',longest)
    for L in (1,2,10,50):
        for t in range(8):
            start=(t+1)*factorial(2*(5+L)+4)+5
            for n in range(start,start+L):
                p,q=chosen(n)
                d=2*(5+n-start)+4-q
                assert 1<d<p and p%d==0
    print('explicit blocks checked',32)

if __name__=='__main__':
    replay(False,256)
    replay(True,256)
    samples(1000000)
