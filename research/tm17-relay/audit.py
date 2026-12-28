"""Independent finite checks of Relay in absolute tape coordinates."""
from pathlib import Path
from math import isqrt
import re

def machine():
    s=Path('src/RelayCore.lean').read_text()
    s=s.split('def table (o : Hole) : Machine 17\n')[1].split('\n\n')[0]
    rows=[]
    for i,line in enumerate(s.splitlines()):
        assert line.split()[1]==(str(i) if i<16 else '_')
        row=[]
        for b,d,q in re.findall(r'some \((true|false),(true|false),(\d+)\)',line):
            row.append((b=='true',1 if d=='true' else -1,int(q)))
        if i==16 and line.endswith(',o)'):
            row.append(None)
        assert len(row)==2
        rows.append(row)
    def enc(a):
        if a is None:return '---'
        b,d,q=a
        return str(int(b))+('R' if d==1 else 'L')+chr(65+q)
    code='_'.join(''.join(map(enc,row)) for row in rows)
    assert len(rows)==17 and code==Path('label.txt').read_text().strip()
    print(code)
    return rows

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def solution(n):
    return next(((n-q,q) for q in range(2,n-1) if prime(n-q) and prime(q)),None)

def program(ns,positive=False):
    assert ns and (not positive or len(ns)==1)
    n=ns[0]
    tape={-n,-n+2,0,4,5}
    if not positive:tape.add(-n-2)
    if positive:tape.update({9,11,13,14})
    slots=[(-n,4)]
    t=4
    for n in ns[1:]:
        x=t+7
        t=x+n+4
        tape.update({x-2,x,x+n+1,t,t+1})
        slots.append((x,t))
    return tape,slots

def execute(rows,ns,positive=False,limit=15000000):
    tape,slots=program(ns,positive)
    s,h,clock=1,0,0
    answers=[]
    def advance(steps):
        nonlocal h,s,clock
        for _ in range(steps):
            assert clock<limit
            a=rows[s][h in tape]
            assert a is not None
            b,d,s=a
            (tape.add if b else tape.discard)(h)
            h+=d
            clock+=1

    for j,(n,(x,t)) in enumerate(zip(ns,slots)):
        assert s==1 and h==x+n
        assert {v for v in tape if x<=v<=t+1}=={x,x+2,h,t,t+1}
        sol=solution(n)
        while True:
            if s==3 and h==t and h-1 not in tape:
                assert h in tape and h+1 in tape
                assert sol is not None
                p,q=sol
                assert {v for v in tape if x<=v<=t+1}=={x,x+p+2,t,t+1}
                answers.append((clock,p,q))
                if j+1<len(ns):
                    advance(3*ns[j+1]+19)
                    break
                if positive:
                    advance(16)
                    assert s==16 and h in tape and rows[s][True] is None
                    return ('halt',clock,h,answers)
                advance(5)
                assert s==4 and h>max(tape) and rows[4][False]==(False,1,4)
                return ('right',clock,h,answers)
            if s==9 and h==x-2:
                assert sol is None
                answers.append((clock,n,'failed'))
                if not positive:
                    advance(1)
                    assert s==16 and h==x-1 and h in tape and rows[s][True] is None
                    return ('halt',clock,h,answers)
                assert h<min(tape) and rows[9][False]==(False,-1,9)
                return ('left',clock,h,answers)
            b,d,s=rows[s][h in tape]
            (tape.add if b else tape.discard)(h)
            h+=d
            clock+=1
            assert clock<=limit
    raise AssertionError

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    rows=machine()
    for n in range(4,33):
        yes=execute(rows,[n],True)
        no=execute(rows,[n])
        assert (yes[0]=='halt')==(solution(n) is not None)
        assert (no[0]=='halt')==(solution(n) is None)
        if n in (4,11,17):print('single',n,'positive',yes,'negative',no)
    print('all single rows 4..32, both polarities checked')
    for ns in ([4,6,8,10,12,14],[5,7,9,11,13],[11,13,15,17],[98,100],[148]):
        result=execute(rows,ns)
        assert (result[0]=='halt')==any(solution(n) is None for n in ns)
        print('search',ns,result)
    tape,slots=program(list(range(4,206,2)))
    for z in range(6,slots[-1][1]+2):
        hit=any(isqrt(z+d)**2==z+d for d in [53,55,59,60,63])
        assert (z in tape)==hit
    print('square support checked at coordinates 6 through',slots[-1][1]+1)
