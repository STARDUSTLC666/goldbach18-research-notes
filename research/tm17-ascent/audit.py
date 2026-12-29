"""Independent absolute-coordinate audit of Ascent17. Finite tests only."""
import math
import re
from pathlib import Path

if not __debug__:
    raise RuntimeError('Run without -O to enable the checks.')

LABEL = '1RO1RL_0LM1RB_1RP0LO_0RA1RE_1LC1RE_1RF1LM_1LH0LG_0LH0LI_0RQ1RL_1LO1LJ_0RN1RD_0RL0RF_0RB1LG_1RN1RB_0RP1LJ_1LE0RI_1RQ1RK'
TABLE = {}
for i,row in enumerate(LABEL.split('_')):
    for bit in range(2):
        w,d,s = row[3*bit:3*bit+3]
        TABLE[i,bit] = int(w), 1 if d=='R' else -1, ord(s)-65
assert len(TABLE)==34
src = (Path(__file__).parent/'src'/'AscentCore.lean').read_text()
board = src.split('def board : Machine 17')[1].split('def trial')[0]
actions = re.findall(r'some \((false|true),(false|true),(\d+)\)',board)
assert len(actions)==34
for i,(w,d,s) in enumerate(actions):
    assert TABLE[i//2,i%2]==(int(w=='true'),1 if d=='true' else -1,int(s))


def cost(n):
    """Independent arithmetic sum over descending trial divisors."""
    t=0
    for d in reversed(range(1,n)):
        k=n-d-1
        t += d+3
        for i in range(k):
            r=i%d
            if r==d-1:
                t += 2*(i+d)+9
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
        assert self.ones=={x-p-1,*range(x-p+1,x),*range(x+1,x+q+2)}, (self.t,x,p,q)

    def descend(self,p,q):
        self.pair(p,q)
        tp,ap=cost(p)
        if not prime(p):
            assert p>=4 and ap>0
            self.advance(tp+ap+2*p+7)
            return p-1,q+1,'left'
        assert ap==0 and q>=2
        tq,aq=cost(q)
        self.advance(tp+q+4+tq)
        assert self.state==3 and ((self.x in self.ones)==(aq>0))
        if prime(q):
            assert aq==0
            self.advance(2*(p+q)+19)
            return p+q+1,3,'advance'
        assert aq>0
        self.advance(aq+2*(p+q)+11)
        return p+q+1,0,'miss'


m=Machine()
m.advance(46)
p,q=3,3
m.pair(p,q)
print('Blank tape start',m.t,'head',m.x)
for n in range(6,99,4):
    assert (p,q)==(n-3,3)
    entry=m.t
    while not prime(p):
        p,q,kind=m.descend(p,q)
        assert kind=='left'
    print(f'Row {n:2} start {entry:9} attempt {m.t:9} at ({p},{q})')
    if n==98:
        break
    p,q,kind=m.descend(p,q)
    assert kind=='advance'
assert (p,q)==(89,9)
assert (entry,m.t)==(4350616,5669798)
for target in [(99,0),(98,1),(97,2),(100,3),(99,4),(98,5),(97,6),(104,0),(103,1)]:
    p,q,kind=m.descend(p,q)
    m.pair(p,q)
    assert (p,q)==target
    print(f'{kind:8} {m.t:10} head {m.x:3} ({p},{q})')
m.advance(cost(p)[0]+3)
assert m.state==5 and m.x>max(m.ones)
assert (m.t,m.x)==(9016449,105)
assert len(m.seen)==34 and max(m.seen.values())==2957
print('F0 right ray',m.t,'head',m.x)
print('Instructions used',len(m.seen))
print('First visits',*(chr(s+65)+str(b)+'='+str(t)
                      for (s,b),t in sorted(m.seen.items(),key=lambda z:z[1])))
