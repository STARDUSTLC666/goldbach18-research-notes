"""Independent absolute-coordinate audit of Ladder17. Finite tests only."""
import math
import re
from pathlib import Path

if not __debug__:
    raise RuntimeError('Run without -O to enable the checks.')

LABEL = '1LP1RA_0LM1RB_0RO1LA_0RQ1RA_1RK1RE_1RF1LM_0LH0LG_1LH1LI_0RE1RL_0RQ1LJ_0RN1RD_0RF0RL_1LC1LG_1RN1RB_---0RB_1LE0LJ_1LB1RO'
TABLE = {}
for i,row in enumerate(LABEL.split('_')):
    for bit in range(2):
        w,d,s = row[3*bit:3*bit+3]
        TABLE[i,bit] = None if w=='-' else (int(w),1 if d=='R' else -1,ord(s)-65)
assert len(TABLE)==34
src = (Path(__file__).parent/'src'/'LadderCore.lean').read_text()
board = src.split('def board : Machine 17')[1].split('def sweepCost')[0]
actions = re.findall(r'none|some \((false|true),(false|true),(\d+)\)',board)
assert len(actions)==34
for i,(w,d,s) in enumerate(actions):
    assert TABLE[i//2,i%2]==(None if not s else (int(w=='true'),1 if d=='true' else -1,int(s)))


def cost(n,top=None):
    """Independent arithmetic sum over descending trial divisors."""
    t=0
    for d in reversed(range(1, n if top is None else top+1)):
        k=n-d-1
        t += d+3
        for i in range(k):
            r=i%d
            if r==d-1:
                t += 2*(i+d)+11
            else:
                t += 2*(i+d-1-r)+7
        if n%d==0:
            return t+k+4,d-1
        t += n+2
    raise AssertionError(n)


def prime(n):
    return n>=2 and all(n%d for d in range(2,math.isqrt(n)+1))


class Machine:
    def __init__(self):
        self.x=self.state=self.t=0
        self.ones=set()
        self.prefix=set()
        self.seen={}

    def advance(self,delta):
        x,s,ones=self.x,self.state,self.ones
        for i in range(delta):
            key=s,int(x in ones)
            if key not in self.seen:
                self.seen[key]=self.t+i
            w,d,s=TABLE[key]
            (ones.add if w else ones.discard)(x)
            x+=d
        self.x,self.state,self.t=x,s,self.t+delta

    def pair(self,p,q):
        x=self.x
        assert self.state==1
        assert self.ones==self.prefix|{x-p-1,*range(x-p+1,x),*range(x+1,x+q+2)}, (self.t,x,p,q)

    def lower(self,p,q):
        self.pair(p,q)
        tp,ap=cost(p)
        assert not prime(p) and p>=4 and ap>0
        self.advance(tp+ap+2*p+3)
        self.pair(p-1,q+1)

    def skip(self,p):
        self.pair(p,1)
        if prime(p):
            self.advance(cost(p)[0]+2*p+9)
            self.pair(p-1,2)
        else:
            self.lower(p,1)

    def attempt(self,p,q):
        self.pair(p,q)
        tp,ap=cost(p)
        assert prime(p) and ap==0 and q>=2
        tq,aq=cost(q)
        x=self.x
        self.advance(tp+q+2+tq)
        assert self.state==3 and ((self.x in self.ones)==(aq>0))
        if prime(q):
            assert aq==0
            n=p+q+2
            tr,ar=cost(n,q+1)
            assert ar>0 and n%(ar+1)==0
            self.advance(2+tr+ar+2*n+3)
            self.skip(n-1)
            return n
        assert aq>0
        self.advance(aq+2*q+3)
        self.prefix.update(range(x-p-1,x))
        self.pair(q-1,0)
        print(f'  Miss at {self.t}, head {self.x} ({q-1},0)')
        self.lower(q-1,0)
        print(f'  Before skip {self.t}, head {self.x} ({q-2},1)')
        self.skip(q-2)
        print(f'  Restart {self.t}, head {self.x} ({q-3},2), old ones {len(self.prefix)}')
        return q-1


m=Machine()
m.advance(80)
m.pair(2,2)
print('Blank tape start',m.t,'head',m.x)
n=4
for cycle in range(2):
    for expected in range(4 if cycle==0 else 8,99,2):
        assert n==expected
        p,q=n-2,2
        m.pair(p,q)
        entry=m.t
        if n==8:
            if cycle==0:
                first8=m.t
                head8=m.x
            else:
                period=m.t-first8
                assert m.x-head8==91
        while not prime(p):
            m.lower(p,q)
            p,q=p-1,q+1
        print(f'Row {n:2} start {entry:9} attempt {m.t:9} at ({p},{q})')
        assert (n!=98)==prime(q)
        if n==98:
            assert (p,q)==(89,9) and 98==79+19 and prime(79) and prime(19)
        n=m.attempt(p,q)
    assert n==8
assert m.t==first8+2*period and m.x==head8+2*91
assert (first8,period)==(838,19109017)
assert set(m.seen)==set(TABLE)-{(14,0)} and max(m.seen.values())==164
print('First 8',first8,'time cycle',period,'head increment 91')
print('Instructions used',len(m.seen))
print('First visits',*(chr(s+65)+str(b)+'='+str(t)
                      for (s,b),t in sorted(m.seen.items(),key=lambda z:z[1])))
