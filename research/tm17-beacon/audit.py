"""Independent absolute head/cell simulation. No role in the Lean proofs."""
from pathlib import Path
import re
from math import isqrt
from beacon_finite import LABEL

def read_lean(module,name):
    data=Path("src",module+".lean").read_text().split("def "+name+" : Machine 17",1)[1].split("\n\n",1)[0]
    pairs=[]
    for line in data.splitlines():
        if "=>" not in line:continue
        row=[]
        for tok in re.finditer(r"none|some \((true|false),(true|false),(\d+)\)",line):
            if tok[0]=="none":row.append("---")
            else:row.append(str(int(tok[1]=="true"))+("R" if tok[2]=="true" else "L")+chr(65+int(tok[3])))
        assert len(row)==2
        pairs.append("".join(row))
    assert len(pairs)==17
    return "_".join(pairs)

standard=read_lean("BeaconCore","machine")
normalized=read_lean("BeaconZero","machine0")
assert standard==LABEL==Path("label.txt").read_text().strip()
assert normalized==Path("label0.txt").read_text().strip()
swap=standard.translate(str.maketrans("AB","BA")).split("_")
swap[0],swap[1]=swap[1],swap[0]
assert "_".join(swap)==normalized
print("both tables read from Lean, state permutation and text labels match")
commands={chr(65+i)+str(b):s[3*b:3*b+3] for i,s in enumerate(standard.split("_")) for b in range(2)}
assert [x for x,y in commands.items() if y=="---"]==["C1"]

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def pair(p,q):
    return {-p-3,-p-2,-p,0,q+2,q+3}
def simulate(mark,limit):
    s="B"
    h=0
    for t in range(limit+1):
        key=s+str(int(h in mark))
        if key in ("B1","Q1","C1","B0"):yield t,key,h,mark
        a=commands[key]
        if a=="---":return
        (mark.add if a[0]=="1" else mark.discard)(h)
        h+=1 if a[1]=="R" else -1
        s=a[2]

def batch(n,k,stride):

    def frame(i):
        m=n+i*stride
        return {stride*i+x for x in pair(m-3,3)}|{5+stride*j+d for j in range(i+1,k+1) for d in range(2)}
    i=0
    resets=[]
    for t,key,h,marks in simulate(frame(0),20000000):
        if key=="B1" and i<=k and h==i*stride and marks==frame(i):
            i+=1
        if key=="Q1":
            m=n+stride*len(resets)
            assert i==len(resets)+1 and h==6+stride*(i-1)
            q=next(q for q in range(3,m-1) if prime(m-q) and prime(q))
            assert {a for a in marks if a<=h}=={-n,1-n,h-q-3,h-1,h}
            resets.append((t,q))
        if key=="B0" and h>max(marks):
            assert i==k+1==len(resets)
            print("batch",n,stride,k+1,"last right prime",resets[-1][1],"B drift starts by step",t)
            return
    raise AssertionError((n,k,stride,i,resets))
for n in (6,8):batch(n,6,4)
batch(148,0,4)
batch(24,1,2)
for q in (4,6,9,12,15,25):
    marks=pair(2,q)
    t,key,h,marks=list(simulate(marks,150000))[-1]
    assert key=="C1" and h==-5 and marks=={-5,q+2,q+3}
    print("terminal suffix",2,q,"C1 at step",t)
print("terminal tests start at a last candidate, not at the beginning of a whole row")
