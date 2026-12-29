"""Independent absolute-coordinate audit of Overlap17. Finite tests only."""
import math
import re
from pathlib import Path

if not __debug__:
    raise RuntimeError('Run without -O to enable the checks.')

LABEL = '0RN1RD_0LM1RB_0RO0LJ_0RQ1RK_1RE1RA_1RF1LM_1LH0LG_0LH0LI_0RE1RL_1LC1LJ_0RP1RK_0RL0RF_0RB1LG_1RN1RB_1LQ0RI_0LP1LJ_1LB1LO'
TABLE = {}
for i,row in enumerate(LABEL.split('_')):
    for bit in range(2):
        w,d,s = row[3*bit:3*bit+3]
        TABLE[i,bit] = None if w=='-' else (int(w),1 if d=='R' else -1,ord(s)-65)
assert len(TABLE)==34
src = (Path(__file__).parent/'src'/'OverlapCore.lean').read_text()
board = src.split('def board : Machine 17')[1].split('def trial')[0]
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
        assert self.ones==self.prefix|{x-p-1,*range(x-p+1,x),*range(x+1,x+q)}, (self.t,x,p,q)

    def lower(self,p,q):
        self.pair(p,q)
        tp,ap=cost(p)
        assert not prime(p) and p>=4 and ap>0
        self.advance(tp+ap+2*p+9)
        self.pair(p-1,q+1)


    def right(self,p,q):
        self.pair(p,q)
        tp,ap=cost(p)
        assert prime(p) and ap==0 and q>=2
        tq,aq=cost(q)
        self.advance(tp+q+8+tq)
        assert self.state==3 and ((self.x in self.ones)==(aq>0))
        if prime(q):
            assert aq==0
            n=p+q
            tr,ar=cost(n,q+1)
            assert ar>0 and n%(ar+1)==0
            self.advance(2+tr+ar+2*n+9)
            self.pair(n-1,3)
            return n-1,3
        assert aq>0 and p>=5
        self.advance(aq+4+q+2+2*(p-2)+5)
        self.pair(p-3,q+3)
        return p-3,q+3


blank=Machine()
blank.advance(200)
assert blank.x==200 and blank.state==13 and blank.ones==set(range(1,200))
m=Machine()
m.state=0
m.ones={-2,0}
m.advance(80)
m.pair(3,3)
print('Two marks at -2 and 0, state A, after',m.t,'head',m.x)
p,q=3,3
for n in range(6,105,2):
    assert (p,q)==(n-3,3)
    print(f'Row {n:3} start {m.t:9} head {m.x:3}',end='')
    entry=m.t
    while True:
        if not prime(p):
            m.lower(p,q)
            p,q=p-1,q+1
        else:
            print(f'  ({p},{q}) at {m.t}',end='')
            p,q=m.right(p,q)
            if p+q!=n:
                break
            print(f' -> ({p},{q}) at {m.t}',end='')
    print()
assert m.t==15223570 and set(m.seen)==set(TABLE)
print(f'Row 106 start {m.t:9} head {m.x:3}')
print('Used instructions',len(m.seen))
print('First visits',*(chr(s+65)+str(b)+'='+str(t)
                      for (s,b),t in sorted(m.seen.items(),key=lambda z:z[1])))


def edge_check(q):
    """A local p=3 test with composite q, outside the standard start."""
    assert q>=3 and q%2==1 and not prime(q)
    n=q+3
    x=Machine()
    x.state=1
    x.ones={-4,-2,-1,*range(1,q)}
    x.pair(3,q)
    left=cost(3)[0]
    right,marker=cost(q)
    edge=left+q+8+right+marker+(4+q+2)
    x.advance(edge+1)
    # The head sees the original left guard. To the right are one
    # mark, a gap, then q+2 consecutive ones.
    assert x.state==9 and x.x==-5
    assert x.ones=={-4,*range(-2,q)}
    # The shortened counter starts at divisor q. The first proper
    # divisor of even n in descending order is n/2, at most q.
    tr,ar=cost(n,q)
    x.advance(2*q+14+(q-1+2+4)+tr+ar)
    assert x.state==10 and x.x==q
    assert x.ones==set(range(-4,q))
    start=x.t
    snapshot=x.state,x.x,x.ones.copy()
    test,mark=cost(n)
    period=2*n+10+test+mark
    assert 6*period==n**3+6*n**2+20*n+60
    assert mark==n//2-1 and ar==mark
    for _ in range(period-1):
        x.advance(1)
        assert x.state!=10 or x.x in x.ones
    x.advance(1)
    assert (x.state,x.x,x.ones)==snapshot
    for _ in range(2):
        x.advance(period)
        assert (x.state,x.x,x.ones)==snapshot
    print(f'Local (3,{q})  anchor {start}  return interval {period}  three returns checked')


for q in [9,15,21,25,27,33,35,49,77,91]:
    edge_check(q)
