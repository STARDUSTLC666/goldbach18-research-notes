"""Finite independent checks for Quick16, using absolute tape coordinates."""
import re
from pathlib import Path
root=Path(__file__).parent
table=next(s for s in (root/'README.md').read_text().splitlines() if s.startswith('1LF1LG_')).split('_')
assert len(table)==16
rows=(root/'src/StreamSim.lean').read_text().split('match i.val with')[1].split('def go')[0]
actions=re.findall(r'\((true|false), (true|false), ([0-9]+)\)',rows)
assert len(actions)==32
for i,(w,d,k) in enumerate(actions):
    tag=str(int(w=='true'))+('R' if d=='true' else 'L')+chr(65+int(k))
    j=3*(1-i%2)
    assert table[i//2][j:j+3]==tag

def sim(q,marks,limit):
    h=0
    tape=set(marks)
    for t in range(limit+1):
        b=int(h in tape)
        yield t,q,b,h,tape
        w,d,q=table[ord(q)-65][3*b:3*b+3]
        (tape.add if w=='1' else tape.discard)(h)
        h+=1 if d=='R' else -1

def at_line(n,h,tape):
    return len(tape)==n-2 and tape==set(range(h-(n-5),h+2))|{h+3}

first={}
for t,q,b,h,tape in sim('A',[],185):
    first.setdefault((q,b),t)
    assert not(q=='M' and b==0 and h+1 not in tape)
    if t==175:assert q=='G' and at_line(8,h,tape)
assert len(first)==32 and max(first.values())==185
print('Blank boot to line 8 at t=175, all 32 actions read through t=185')
print('First-read times for bits 0,1:',[(q,first[q,0],first[q,1]) for q in sorted(set('ABCDEFGHIJKLMNOP'))])
def prime(x):
    return x>=2 and all(x%k for k in range(2,x))
for n in range(4,375,2):
    assert any(prime(p) and prime(n-p) for p in range(2,n))
print('Even inputs from 4 through 374 verified by trial division')
# Supply a hypothetical report shape, without assuming it is reached from blank.
result=[]
for n in range(8,102,2):
    for t,q,b,h,tape in sim('M',range(2,n),2000000):
        if q=='G' and at_line(n+2,h,tape):
            result.append(t)
            break
        assert t==0 or not(q=='M' and b==0 and h+1 not in tape)
    else:raise AssertionError(n)
print('Injected M00 configurations for even n from 8 through 100 reach line n+2')
print('First and last sample steps:',result[0],result[-1])
