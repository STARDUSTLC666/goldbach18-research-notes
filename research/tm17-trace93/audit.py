"""Independent cell-by-cell check of the observable words and witnesses."""
from pathlib import Path
from math import isqrt
from itertools import combinations
import re

def source(name):
    return Path("src",name+".lean").read_text()

def rows(name):
    s=Path(name+".txt").read_text().strip().split("_")
    assert len(s)==(18 if name=="ref" else 17)
    assert all(len(r)==6 for r in s)
    return s

def check_table(name,src,decl):
    defs=source(src).split("def "+decl+" : Machine ")[1].splitlines()[1:]
    out=[]
    for line in defs:
        if not line.startswith("  | "):
            break
        opts=re.findall(r"none|some \((?:true|false),(?:true|false),[0-9]+\)",line)
        assert len(opts)==2,line
        row=""
        for v in opts:
            if v=="none":
                row+="---"
            else:
                w,d,j=v[6:-1].split(",")
                row+=str(int(w=="true"))+("R" if d=="true" else "L")+chr(int(j)+65)
        out.append(row)
    assert out==rows(name)

def simulate(name,start,limit):
    m=rows(name)
    cells=set()
    h=0
    s=start
    trace=[]
    for t in range(limit):
        b=int(h in cells)
        step=m[s][3*b:3*b+3]
        if step=="---":
            return trace,(t,s,b,h)
        w,d,z=step
        trace.append((4*b+2*(d=="R")+int(w),s))
        (cells.add if w=="1" else cells.discard)(h)
        h+=1 if d=="R" else -1
        s=ord(z)-65
    return trace,None

for args in (("stop","TraceData","stop"),("silent","TraceData","silent"),
             ("alt","Shortcut","table"),("ref","TraceReference","ref")):
    check_table(*args)
obs=list(map(int,Path("word").read_text().strip()))
assert len(obs)==1025
assert [x for x,_ in simulate("ref",0,1025)[0]]==obs
packed=int(re.search(r"def word : ℕ := (\d+)",source("TraceData"))[1])
tail=int(re.search(r"let x := (\d+) >>>",source("TraceWitness"))[1])
assert [packed>>(3*i)&7 for i in range(207)]==obs[:207]
assert [tail>>(2*i)&3 for i in range(818)]==[v%4 for v in obs[207:]]
for name,start in (("alt",0),("silent",4),("silent0",0),("stop",4),("stop0",0)):
    t,halt=simulate(name,start,1026)
    L=1024 if name.startswith("stop") else 1025
    assert [j for j,_ in t[:L]]==obs[:L]
    used={(s,x//4) for x,s in t[:207]}
    assert len(used)==33 and (16,1) not in used
    if L==1024:
        assert halt==(1024,16,1,8)
    else:
        assert halt is None and t[1025][0]%4!=simulate("ref",0,1026)[0][-1][0]%4
    print(name,"start",start,"matched",L,"slots at 207",len(used),"halt in 1026 checks",halt)

def conflict(i,j):
    while max(i,j)<207 and obs[i]//4==obs[j]//4:
        if obs[i]!=obs[j]:
            return True
        i+=1
        j+=1
    return False
anchors=[43,4,33,89,204,17,146,188,193,19,160,73,77,148,23]
assert all(conflict(x,y) for x,y in combinations(anchors,2))
assert [[j for j in anchors if not conflict(i,j)] for i in (16,52,56)]==[[89],[89],[19]]
assert obs[16:19]==obs[52:55]==obs[89:92] and obs[55]==obs[56] and conflict(57,92)
print("verified 15 distinct representatives and the three alternatives")
for name in ("stop","silent"):
    m=rows(name)
    m[0],m[4]=m[4],m[0]
    assert [k.translate(str.maketrans("AE","EA")) for k in m]==rows(name+"0")
small=int(re.search(r"def small .*? := \((\d+) >>>",source("TraceBound"))[1])
def prime(p):
    return p>=2 and all(p%j for j in range(2,isqrt(p)+1))
ps=[(small>>(7*i))&127 for i in range(1025)]
assert all(prime(p) and prime(2*i+4-p) for i,p in enumerate(ps))
print("verified prime pairs for every even integer from 4 to 2052")
