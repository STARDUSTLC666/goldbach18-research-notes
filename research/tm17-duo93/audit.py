"""Independent elementary simulation. Every iteration executes one table entry."""
from pathlib import Path
from math import isqrt
import re
raw = Path(__file__).with_name("table.txt").read_text().strip().split("_")
assert len(raw)==17 and all(len(row)==6 for row in raw)
def move(t):
    w,d,j=t
    assert w in "01" and d in "LR" and "A"<=j<="Q"
    return int(w), {"L":-1,"R":1}[d],ord(j)-65
table=tuple(move(a[i:i+3]) for a in raw for i in (0,3))
source = Path(__file__).with_name("src").joinpath("DuoCore.lean").read_text()
declaration = source.split("def table : Machine 17",1)[1].split("def code",1)[0]
records = re.findall(r"^  [|] (\d+|_) => (.*)$",declaration,re.MULTILINE)
assert [x for x,_ in records] == [str(i) for i in range(16)]+["_"]
steps = re.findall(r"some \((true|false),(true|false),(\d+)\)",declaration)
assert tuple((int(w=="true"),1 if d=="true" else -1,int(j)) for w,d,j in steps)==table
def prime(n):
    return n>1 and all(n%d for d in range(2,isqrt(n)+1))
def simulate(n):
    left = -n-3
    m = {left,left+1}
    state,pos = 15,0
    p,q=n-2,2
    trace = []
    targets = {}
    seen = set()
    for step in range(14000000):
        bit=pos in m
        if state==1 and not bit and pos==left+p+3:
            req={left,left+1,left+3}|set(range(pos+1,pos+q+2))
            if m==req:
                assert (p,q) not in seen
                if not seen:assert step==2*n+10
                seen.add((p,q))
                tag="left" if not prime(p) else ("right" if not prime(q) else "rise")
                if q==1 and prime(p):tag="loop"
                print(f"{step:>10}   {p:>3} + {q:<2}   {tag}")
                trace.append((step,p,q,tag))
                if tag=="rise":
                    targets[left+p+q+5]=(p,q)
                    p,q=p+q+1,1
                elif tag!="loop":p,q=p-1,q+1
        if state==3 and not bit and pos in targets:
            a,b=targets.pop(pos)
            assert m=={left,left+1,left+a+3}
            print(f"{step:>10}   {a:>3} + {b:<2}   confirmed")
        if state==1 and not bit and pos-1 in m:
            key=(state,pos,frozenset(m))
            for j in range(2):
                w,d,state=table[state*2+(pos in m)]
                (m.add if w else m.discard)(pos)
                pos+=d
            assert key==(state,pos,frozenset(m))
            assert trace[-1][1:]==(101,1,"loop")
            print(f"{step:>10}   reached B0/M1 loop at {pos:+d}")
            return trace,step
        w,d,state=table[state*2+bit]
        (m.add if w else m.discard)(pos)
        pos+=d
    raise AssertionError("simulation limit")
if __name__=="__main__":
    tr,t=simulate(98)
    assert len(tr)==22
    assert t==5215052
    print("Arithmetic cross-check of the long block (no tape simulation)")
    pairs=[]
    missed=0
    for n in range(47326694,47326914,2):
        for q in range(2,n-1):
            if prime(n-q):
                if prime(q):
                    pairs.append((n-q,q))
                    break
                missed+=1
        assert prime(n+1)==(n==47326912)
    assert len(pairs)==110
    print("rows",len(pairs),"first pair",pairs[0],"last pair",pairs[-1])
    print("Right composites before successful pairs",missed)
    assert pairs[0]==(47326651,43) and pairs[-1]==(47326679,233)
    assert missed==174
