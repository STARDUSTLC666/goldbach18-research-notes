"""Independent raw table regression. Run python3 audit.py. No Lean output is read."""
from pathlib import Path
from math import isqrt

raw=(Path(__file__).parent/'table.txt').read_text().strip()
labels='ABCDEFGHIJKLMNOP'
rules=[]
for row in raw.split('_'):
    if len(row)!=6: raise ValueError('row width')
    for a in (row[:3], row[3:]):
        rules.append(None if a=='---' else (int(a[0]),1 if a[1]=='R' else -1,labels.index(a[2])))
assert len(rules)==32 and rules.count(None)==1 and rules[8] is None

def prime(a):
    return a>=2 and all(a%i for i in range(2,isqrt(a)+1))

def run(seq):
    tape={-1}
    right=0
    for n in seq:
        tape.update([right,right+n+1,right+n+4])
        right+=n+5
    assert len(tape)==1+3*len(seq)
    h=0
    state=labels.index('I')
    steps=0
    def advance():
        nonlocal h,state,steps
        op=rules[2*state+(h in tape)]
        if op is None: return False
        w,d,state=op
        if w: tape.add(h)
        else: tape.discard(h)
        h+=d
        steps+=1
        if steps>50000000: raise RuntimeError('step budget reached')
        return True
    x=0
    cert={-1}
    for n in seq:
        assert h==x and state==8 and {y for y in tape if y<x}==cert
        a=next((i for i in range(n-2,1,-1) if prime(i) and prime(n-i)),0)
        while advance():
            if h==x+n+5 and state==8: break
        if a:
            assert h==x+n+5 and state==8
            cert.update([x,x+a+2,x+n+4])
            x+=n+5
            assert {y for y in tape if y<x}==cert
        else:
            assert state==4 and h not in tape and h+1 in tape
            assert all(i not in tape for i in range(h+2,h+n+2)) and h+n+2 in tape
            print('failure',n,'steps',steps,'head',h,'E0')
            return steps
    print('accepted',len(seq),'rows, steps',steps,'head',h)
    for _ in range(4100): assert advance()
    assert state==1 and h==x+4098
    return steps-4100

assert run([4,6,11,8])==2102
run(list(range(4,100,2)))
run([15,5,6,5,9,15,4,21,13])
print('finite checks passed')
