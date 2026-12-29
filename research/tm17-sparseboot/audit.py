"""Independent absolute-coordinate simulation, finite tests only."""
from math import isqrt
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Assertions must remain enabled.")

machine = '0RK0RA_0RB1LM_1LJ0LP_0RE1RQ_0RE0LC_0LM0RF_1LG0LH_1LI1LH_0RL1RA_0LJ1RI_0RD1RN_1RF1RL_0LG1RB_0RB0RN_1RP1LE_1LO0LB_0RL1RO'
alphabet = 'ABCDEFGHIJKLMNOPQ'
table = {}
for state, row in zip(alphabet, machine.split('_'), strict=True):
    for bit in (False, True):
        w, side, target = row[3*bit:3*bit+3]
        table[state, bit] = (w=='1', 1 if side=='R' else -1, target)

# Cross-check the independent string against the literal Lean definition.
source = (Path(__file__).resolve().parent/'src'/'CascadeCore.lean').read_text()
rows = source.split('def board : Machine 17')[1].split('def trial')[0]
legs = re.findall(r'some \((true|false),(true|false),(\d+)\)',rows)
assert len(legs)==34
for i,(w,side,t) in enumerate(legs):
    assert table[alphabet[i//2],bool(i%2)] == (w=='true',1 if side=='true' else -1,alphabet[int(t)])

def pair(p,q):
    return {-p-2,-p,0,q+2,q+3}

class TM:
    def __init__(self, state, cells):
        self.q, self.tape = state, set(cells)
        self.clock = self.x = 0
        self.seen = {}

    def advance(self, n):
        x, c, q = self.x, self.tape, self.q
        for i in range(n):
            key = q, x in c
            if key not in self.seen:
                self.seen[key] = self.clock+i
            w, dx, q = table[key]
            (c.add if w else c.discard)(x)
            x += dx
        self.x, self.q, self.clock = x, q, self.clock+n

    def check(self, q, expected):
        assert self.q==q and self.tape=={i+self.x for i in expected}, self.clock

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def trial(n,top=None):
    total = 0
    for d in range(top or n-1,0,-1):
        s = n-d-1
        total += d+3+sum(2*(i+d)+9 if i%d==d-1 else
                         2*(i+d-i%d-1)+7 for i in range(s))
        if n%d==0:
            return total+s+4,d-1
        total += n+2
    raise AssertionError(n)

def launch(n):
    m = TM('Q', {-n-3, 0})
    m.advance(2*n+11)
    m.check('B',pair(n,0))
    for q in range(3):
        p = n-q
        m.check('B',pair(p,q))
        t,a = trial(p)
        m.advance(t)
        if prime(p):
            assert q==1 and a==0
            m.advance(15)
            m.check('B',{-n-6,-5,-2})
            return None
        assert a>0
        m.advance(a+2*p+5)
    m.check('B',pair(n-3,3))
    return m

for n in range(6,42,2):
    probe = launch(n)
    assert (probe is None) == prime(n-1)
    print(f'n={n:2}', 'B drift' if probe is None else f'row reached at step {probe.clock}')

m = launch(10)
assert m.clock==892 and m.x==-4
down = 0
for n in range(10,99,2):

    p,q = n-3,3
    m.check('B',pair(p,q))
    start = m.clock
    while not prime(p):
        t,a = trial(p)
        assert a>0
        m.advance(t+a+2*p+5)
        down += 1
        p,q = p-1,q+1
        m.check('B',pair(p,q))
    print(f'row {n:2} start {start:9} attempt {m.clock:9} at ({p},{q})')
    tp,ap = trial(p)
    tq,aq = trial(q)
    assert ap==0
    m.advance(tp+q+4+tq)
    if not prime(q):
        assert (n,p,q,aq)==(98,89,9,2) and prime(79) and prime(19)
        m.check('D',{-100,-9,2,3})
        assert (start,m.clock-tp-q-4-tq,m.clock)==(10002062,11321232,11728305)
        print('Last right-composite gate reached at',m.clock)
        m.advance(525)
        m.check('E',{-105,-14,-5})
        print('Final E0 ray reached at',m.clock)
        break
    assert aq==0
    m.check('D',{-n-4,-q-2,0,1})
    m.advance(10)
    m.check('B',{-n-2,-q,0,4,5})
    t,a = trial(n,q-1)
    assert a>=1
    m.advance(t)
    m.check('D',{a-n-2,a,a+4,a+5})
    m.advance(a+2*n+5)
    m.check('B',pair(n-1,3))
else:
    raise AssertionError('Expected a right-composite exit.')

assert down==68 and m.clock==11728830
assert set(m.seen)==set(table) and max(m.seen.values())==1244
print('Left-composite decrements before the 98 exit',down)
print('Number of executed instructions',len(m.seen))
print('First use of each instruction',*(s+str(int(b))+'='+str(t)
      for (s,b),t in sorted(m.seen.items(),key=lambda item:item[1])))
