"""Independent elementary simulation. Every iteration executes one table entry."""
from pathlib import Path
from math import isqrt
import re
raw = Path(__file__).with_name("shift.txt").read_text().strip().split("_")
assert len(raw)==17 and all(len(row)==6 for row in raw)
def move(t):
    w,d,j=t
    assert w in "01" and d in "LR" and "A"<=j<="Q"
    return int(w), {"L":-1,"R":1}[d],ord(j)-65
table=tuple(move(a[i:i+3]) for a in raw for i in (0,3))
source = Path(__file__).with_name("src").joinpath("ShiftCore.lean").read_text()
declaration = source.split("def table : Machine 17",1)[1].split("def code",1)[0]
records = re.findall(r"^  [|] (\d+|_) => (.*)$",declaration,re.MULTILINE)
assert [x for x,_ in records] == [str(i) for i in range(16)]+["_"]
steps = re.findall(r"some \((true|false),(true|false),(\d+)\)",declaration)
assert tuple((int(w=="true"),1 if d=="true" else -1,int(j)) for w,d,j in steps)==table
def prime(n):
    return n>1 and all(n%d for d in range(2,isqrt(n)+1))
def point(left,p,q):
    h=left+p+3
    return 1,h,{left,left+1,left+3}|set(range(h+1,h+q+1))
def simulate():
    left = -12
    m = {left,left+1}
    state,pos = 14,0
    p,q = 9,1
    trace=[]
    targets={}
    seen=set()
    for step in range(50000000):
        bit=pos in m
        if state==1 and not bit and pos==left+p+3 and (state,pos,m)==point(left,p,q):
            assert (p,q) not in seen
            seen.add((p,q))
            tag="left" if not prime(p) else ("right" if not prime(q) else "rise")
            print(f"{step:>10}   {p:>3} + {q:<2}   {tag}")
            trace.append((step,p,q,tag))
            if p==101 and q==3:
                assert not targets
                return trace
            if tag=="rise":
                targets[left+p+q+4]=(p,q)
                p,q=p+q-1,3
            elif tag=="left":p,q=p-1,q+1
            else:p,q=p-2,q+2
        if state==3 and not bit and pos in targets:
            a,b=targets.pop(pos)
            assert m=={left,left+1,left+a+2}
            print(f"{step:>10}   {a:>3} + {b:<2}   confirmed")
        w,d,state=table[state*2+bit]
        (m.add if w else m.discard)(pos)
        pos+=d
    raise AssertionError("simulation did not reach row 104")
trace=simulate()
assert trace[:3]==[(26,9,1,"left"),(399,8,2,"left"),(576,7,3,"rise")]
assert [p+q for _,p,q,tag in trace if tag=="rise"]==list(range(10,105,2))
assert [(p,q) for _,p,q,tag in trace if tag=="right" and p+q==98]==[(89,9),(83,15)]
def small(p,q,t):
    state,pos,m=point(0,p,q)
    for _ in range(t):
        w,d,state=table[state*2+(pos in m)]
        (m.add if w else m.discard)(pos)
        pos+=d
    return state,pos,m
assert small(1,9,2)==point(0,1,9)
print("Independent synthetic p=1 trial returns after two steps.")
