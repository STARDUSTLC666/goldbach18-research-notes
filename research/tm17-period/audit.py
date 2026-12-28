"""Independent absolute-coordinate simulation of the Period17 control."""
from pathlib import Path
from math import isqrt

root=Path(__file__).resolve().parent
label=(root/"label.txt").read_text().strip()
assert (root/"src/PeriodStep.lean").read_text().count("abbrev liveJ : Hole := some (true,true,8)")==1
source=(root/"src/PeriodCore.lean").read_text()
lines=source.split("def table (o : Hole) : Machine 17\n",1)[1].split("\n\n",1)[0].splitlines()
assert len(lines)==17

def instr(a):
    if a=="---":
        return ("none",None)
    w,d,s=a
    return (f"some ({str(w=='1').lower()},{str(d=='R').lower()},{ord(s)-65})",
            (w=="1",1 if d=="R" else -1,ord(s)-65))

trans=[]
for i,row in enumerate(label.split("_")):
    (x,u),(y,v)=(instr(a) for a in [row[:3],row[3:]])
    if i==9:
        assert y=="some (true,true,8)"
        y="o"
    assert lines[i]==f"  | {i if i<16 else '_'} => ({x},{y})"
    trans.extend([u,v])
assert len(trans)==34 and trans.count(None)==1 and trans[29] is None
print("Table agrees with PeriodCore and PeriodStep")

def prime(m):
    return m>=2 and all(m%d for d in range(2,isqrt(m)+1))

def check(n,k):
    """k=0 tests the failure signal only. k>0 verifies k complete rows."""
    a=1-n
    guard={a-1,a}
    tail={5+4*j+b for j in range(k+1) for b in (0,1)}
    ones=guard|tail|{a+2,0}
    state,head=1,0
    good=[]
    for t in range(25_000_000):
        code=2*state+int(head in ones)
        if code==19 and head+3 in ones:
            assert k==0 and head==a
            assert not any(prime(q) and prime(n-q) for q in range(2,n))
            return t,"signal",head,[]
        if code==33:  # Q1 is the second bit of the old right marker.
            assert len(good)<k
            j=len(good)
            m=n+4*j
            assert head==6+4*j
            rem=ones-guard-tail
            assert len(rem)==1
            pivot=next(iter(rem))
            p,q=pivot-a-2,head-pivot-3
            assert p+q==m and prime(p) and prime(q)
            assert q==min(y for y in range(3,m-1) if prime(y) and prime(m-y))
            good.append(f"{p}+{q}")
            tail-={head-1,head}
        if k and code==3 and head==4*k and len(good)==k and ones==guard|tail|{a+2,head}:
            return t,"entry",head,good
        move=trans[code]
        assert move is not None
        w,d,state=move
        if w: ones.add(head)
        else: ones.discard(head)
        head+=d
    raise RuntimeError("finite audit limit reached")

print("start blocks steps outcome head decompositions")
for n,k in [(6,6),(8,6),(10,5),(16,4),(98,1),(11,0),(17,0),(23,0)]:
    t,result,h,answers=check(n,k)
    print(n,k,t,result,h," ".join(answers) or "-")
