"""Independent finite tests. This is not a substitute for checking the Lean proof."""
from pathlib import Path
from itertools import combinations
import re

root = Path(__file__).resolve().parent
src = root / "src"
def table(file, name):
    lean = (src / ('Witness.lean' if name in ('gate','quick') else 'Boundary.lean')).read_text()
    part = lean.split(f'def {name} : Machine ')[1].split('\n\n')[0]
    n = int(part.splitlines()[0])
    out = {}
    raw = (root / file).read_text().strip().split('_')
    assert len(raw) == n
    for i,b,cell in re.findall(r'^  \| (\d+|_),(true|false) => (.*)$',part,re.M):
        q = n-1 if i=='_' else int(i)
        j = int(b=='true')
        token=raw[q][3*j:3*j+3]
        if cell=='none':
            assert token=='---'
            out[q,j]=None
        else:
            w,r,k = cell[6:-1].split(',')
            t = int(k)
            assert token==('1' if w=='true' else '0')+('R' if r=='true' else 'L')+chr(65+t)
            assert 0<=t<n
            out[q,j]=(int(w=='true'),int(r=='true'),t)
    assert len(out)==2*n
    return out

def run(trans,limit):
    left,right=[],[]
    q=x=0
    rows=[]
    for _ in range(limit):
        b=right.pop() if right else 0
        val=trans[q,b]
        if val is None:break
        w,r,t=val
        rows.append((q,b,x,w+2*r))
        if r:
            left.append(w)
            x+=1
        else:
            right.extend([w,left.pop() if left else 0])
            x-=1
        q=t
    return rows

Q,G,H,F = [run(table(f+'.txt',name),2800) for f,name in
           [('table0','quick'),('gate','gate'),('near','near'),('branch','branch')]]
def actions(v):return [a[3] for a in v]
def count(v):return len(set((q,b) for q,b,x,w in v))
assert len(Q)==2800 and actions(Q)==actions(G)
assert len(H)==200 and actions(H)==actions(Q[:200]) and count(H)==31
assert len(F)==427 and actions(F[:199])==actions(Q[:199]) and F[199][3]!=Q[199][3]
print('verified four transition tables, common 2800 actions, partial runs of 200 and 427 steps')
def samples(text):
    return {key:tuple(map(int,(a,b,c))) for key,a,b,c in
            re.findall(r'def (\w+) : Sample := ⟨(\d+),(\d+),(\d+)⟩',text)}
Z=samples((src/'Observations.lean').read_text()+(src/'SmallSamples.lean').read_text())
assert len(Z)==11
def audit(key,start,end,bits,extra=False):
    size,data,labels=Z[key]
    assert size==end-start
    seen={}
    digits=[]
    for i in range(start,end+int(extra)):
        q,b,x,w=Q[i]
        v=(data>>(4*(i-start)))&15
        assert v%4==w
        if x in seen:
            assert v//4==seen[x]==b
        elif i in bits:
            assert v//4==bits[i]
        else:
            assert v>=8
        seen[x]=w%2
        digits.append(v)
    ids=[(labels>>(10*i))&1023 for i in range(14)]
    for a,b in combinations(ids,2):
        for k in range(12):
            assert max(a,b)+k<size
            i,j=digits[a+k],digits[b+k]
            assert i//4==j//4 and i<8
            if i!=j:break
        else:raise AssertionError((key,a,b))
    print(key,start,end,[(i,Q[i][2]-Q[start][2],v) for i,v in bits.items()],'91 distinct-state pairs')
for i,(a,b,k) in enumerate([(0,300,43),(320,780,432),(880,1690,1086),(1810,2800,2588)]):
    assert count(Q[a:b])==32
    for j in range(2):audit(f't{i}{j}',a,b,{k:j})
for letter,assign in zip('ABC',[{43:1},{43:0,17:0},{43:0,17:1}]):
    audit('first'+letter,0,200,assign,True)
gaps=re.findall(r'def gap\d : Word := moves ⟨(\d+),(\d+),0⟩',(src/'Script.lean').read_text())
assert len(gaps)==3
for (l,w),a,b in zip(gaps,[300,780,1690],[320,880,1810]):
    assert int(l)==b-a
    assert [int(w)>>(4*i)&3 for i in range(int(l))]==actions(Q[a:b])
print('three gaps and all sample masks checked. Finite regression only.')
