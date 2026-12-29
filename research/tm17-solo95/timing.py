"""Compare two elementary simulations with arithmetic trial costs.
The finite audit is independent of the Lean implication for a first bad row.
Run 'python3 timing.py' for the log check or 'python3 timing.py 98' for a row.
"""
from functools import lru_cache
from pathlib import Path
import re
import sys

@lru_cache(None)
def divide(n, upper):
    """Return time, saved marker, using the largest divisor <= upper."""
    assert 1 <= upper < n
    ticks = 0
    for d in range(upper, 0, -1):
        e, t = d - 1, n - d - 1
        ticks += e + 4
        for i in range(t):
            r = i % d
            ticks += (2*(i+1+e)+9 if r==e else 2*(i+e-r)+7)
        if n % d == 0:
            return ticks + t + 4, e
        ticks += n + 2
    raise AssertionError("divisor 1 missing")

def event(p,q):
    """Return outcome, ticks to next point in Shift, extra ticks in Solo."""
    t,a = divide(p,p-1)
    if a:
        return "left",t+(p-a+2)+(p+5),0
    u,b = divide(q,q-1)
    both = t + q+3 + u
    if b:
        return "right",both+(q-b+2)+(p+1)+(p+4),4
    n = p+q
    v,c = divide(n,q)
    assert c>0
    return "rise",both+7+v+(n-c+2)+(n+5),2

def rows(last):
    assert last >= 10 and last%2 == 0
    shift, solo, rights = 576,555,0
    for n in range(10,last+1,2):
        p, q = n-3,3
        while p>1:
            kind, cost, extra = event(p,q)
            assert solo+21 == shift+(n-10)+4*rights
            yield shift,solo,p,q,kind
            shift += cost
            solo += cost+extra
            if kind=="rise":
                break
            steps=1 if kind=="left" else 2
            rights+=int(kind=="right")
            p,q=p-steps,q+steps
        else:
            assert p==1 and q==n-1
            assert solo+21==shift+(n-10)+4*rights
            assert n**4 + 4*n**2 + 14944 <= 32*shift
            assert n**4 + 4*n**2 + 14272 <= 32*solo
            yield shift,solo,p,q,"cycle entry"
            return

def read(name):
    log=Path(__file__).parent/"logs"/(name+"-audit.log")
    return [(int(t),int(p),int(q),tag) for t,p,q,tag in
            re.findall(r"(\d+)\s+(\d+) \+ (\d+)\s+(left|right|rise)",log.read_text())]
def audit():
    a,b=read("shift"),read("solo")
    a=a[a.index((576,7,3,"rise")):]
    b=b[b.index((555,7,3,"rise")):]
    assert len(a)==len(b)
    got=[]
    for x,y,p,q,tag in rows(104):
        j=len(got)
        assert a[j]==(x,p,q,tag) and b[j]==(y,p,q,tag), (a[j],b[j],x,y)
        got.append((x,y,p,q,tag))
        if p+q in (10,12,98,104):
            print(f"{x:>10} {y:>10}  {p:3}+{q:<3} {tag:<6}  delta={y-x:+3}")
        if p+q==104:
            break
    assert len(got)==len(a)
    print(f"Matched {len(got)} points per table through the start of row 104.")
if __name__=="__main__":
    if len(sys.argv)==1:
        audit()
    else:
        n=int(sys.argv[1])
        for x,y,p,q,tag in rows(n):
            if p+q==n or tag=="cycle entry":
                print(x,y,p,q,tag)
