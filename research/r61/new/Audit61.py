"""Read Search61 output and Patterns61. This cross-check uses absolute
coordinates and finite sets of ones on a tape without a fixed window."""
import itertools
import re
import sys
from collections import Counter
from pathlib import Path

# A0 is a genuine missing transition. The code for a missing entry is 0.
BASE = """--- 1RB 0RR 1RG 0LP 1LC 0LF 0RQ 0RO 0LJ 1LQ 0LD
0RO 0RH 0LK 1RI 0LJ 1RH 1LP 1LJ 1RP 1LL 1RN 1LM
1RN 1LK 0RO 1RN 0RD 1RA 0RO 1LC 1LE 1RQ 1RK 1LD""".split()
def code(x):
    return 0 if x=='---' else 1+4*(ord(x[2])-65)+2*(x[1]=='R')+int(x[0])
def base(k):
    a=BASE.copy()
    if k:
        a[2],a[8],a[11]='0LF','1LH','1LR' if k==1 else '0LR'
        a[34],a[35]='---','0RO' if k==1 else '0RJ'
    return list(map(code,a))
def pair(p,q):
    return set(range(p+1))|set(range(p+2,p+q+3))

def merge(row,p,q,cap):
    t=pair(p,q)
    goal=pair(p+q,2)
    s=14
    x=0
    used=[0]*36
    for i in range(1,cap+1):
        j=2*s+(x in t)
        a=row[j]
        assert a!=0
        used[j]=a
        a-=1
        if a&1:t.add(x)
        else:t.discard(x)
        x+=1 if a&2 else -1
        s=a//4
        if s==14 and len(t)==len(goal) and t=={x+k for k in goal}:
            return i,bytes(used)
    raise ValueError((p,q,cap))

def data():
    text=Path(__file__).with_name('Patterns61.lean').read_text()
    d={}
    for r,n in re.findall(r'\(\[([0-9,]+)\],([0-9]+)\)',text):
        pat=bytes(map(int,r.split(',')))
        assert len(pat)==36 and not pat[0] and pat not in d
        assert merge(pat,2,25,int(n))==(int(n),pat)
        d[pat]=int(n)
    assert len(d)==89
    for x,y in itertools.combinations(d,2):
        assert any(x[i] and y[i] and x[i]!=y[i] for i in (12,20,22,24,34,35))
    return d

def scan(proofs):
    logs=Counter()
    seen=set()
    pats=set()
    for line in sys.stdin:
        if line.startswith('base='):continue
        assert line.startswith('merge ')
        k,a,b,r,x,y,n,*m=map(int,line.split()[1:])
        assert k in range(3) and (a,b) in ((12,20),(22,24))
        row=base(k)
        if k:row[34]=r+1
        assert row[34]==r+1
        row[a],row[b]=x+1,y+1
        for p,q in [(2,2),(2,3),(3,2),(2,5),(2,7),(2,11),(2,13)]:
            merge(row,p,q,512)
        pat=bytes(z+1 for z in m)
        assert (n,pat)==merge(row,2,25,512)
        assert proofs[pat]==n
        logs[k,a]+=1
        seen.add(bytes(row))
        pats.add(pat)
    assert pats==proofs.keys()
    assert sum(logs.values())==6055 and len(seen)==5908
    print('first seven plus incorrect merge, settings',sum(logs.values()),'distinct',len(seen))
    return seen,logs

def verify():
    if not __debug__:raise RuntimeError("use Python with assertions enabled")
    proofs=data()
    print('distinct patterns',len(proofs),'merge step range',min(proofs.values()),max(proofs.values()))
    print('labelled completions fixing A0',sum(73**(p.count(0)-1) for p in proofs))
    seen,logs=scan(proofs)
    blocked=set()
    for k in range(3):
        for i,j in [(12,20),(22,24)]:
            orig=base(k)
            free={i,j} | ({34} if k else set())
            rows=set()
            for p in proofs:
                if any(x!=0 and x!=orig[a] and a not in free for a,x in enumerate(p)):continue
                choices=[range(73) if a in free and not p[a] else [p[a] or x]
                         for a,x in enumerate(orig)]
                for t in itertools.product(*choices):
                    assert bytes(t) not in rows
                    rows.add(bytes(t))
            print('base',k,'slots',i,j,'passed',logs[k,i],'excluded',len(rows),'prior',len(rows & blocked))
            blocked.update(rows)
    assert seen<=blocked and len(blocked)==72131
    print('distinct excluded in search',len(blocked),'beyond observed',len(blocked-seen))

if __name__=='__main__':verify()
