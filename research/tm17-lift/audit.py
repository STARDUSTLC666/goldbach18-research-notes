"""Absolute-coordinate cross-checks. The finite tests are not proof inputs."""
from math import isqrt
from pathlib import Path

if not __debug__:
    raise RuntimeError('Run with assertions enabled')

spec = '1RK1RA_0LE0RB_0RC1RQ_1LO1RD_0LG---_1LM0RF_1LG0LH_1LH1LI_0RA1RL_0LO1LD_0RD1RN_1RF0RL_0LG1RB_0RB0RN_0RC0LP_0LJ1LP_0LJ1RN'
def move(code):
    if code in ('---', '???'):
        return None
    return int(code[0]), (1 if code[1] == 'R' else -1), ord(code[2])-65

def action(code):
    if code == '???':
        return 'o'
    if code == '---':
        return 'none'
    w, d, q = move(code)
    return f"some ({str(bool(w)).lower()},{str(d==1).lower()},{q})"

rows = spec.split('_')
board = {(s, b): move(row[3*b:3*b+3]) for s, row in enumerate(rows) for b in range(2)}
lines = [f"  | {s if s<16 else '_'} => ({action(r[:3])},{action(r[3:])})"
         for s, r in enumerate(rows)]
assert '\n'.join(lines) in (Path(__file__).parent/'src/LiftTrial.lean').read_text()
def machine(table, start, cells, limit):
    tape = set(cells)
    h, s = 0, start
    for t in range(limit + 1):
        yield t, h, s, tape
        m = table[s, h in tape]
        if m is None:
            return
        w, d, s = m
        (tape.add if w else tape.discard)(h)
        h += d

def prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n) + 1))

print('Verified all 34 instruction slots against LiftTrial.lean')

def entry(p,u,k):
    return {-p,-p-1}|set(range(1,u+1))|set(range(u+2,u+k+2))

def cost(n):
    for d in range(n-1,0,-1):
        e=n-d-1
        yield d+3+sum(2*(i+d)+9 if i%d==d-1 else 2*(i+d-i%d-1)+7 for i in range(e))
        if n%d==0:
            yield e+4
            return
        yield n+2

def expected(p,u,k):
    q=u+k+1
    total=p+q
    def marker(v):
        return max(d-1 for d in range(1,v) if v%d==0)
    time=sum(cost(p))
    if not prime(p):
        return time+2*p+marker(p)+11,(p-1,u+1,k),'left'
    time+=q+3+sum(cost(q))+2*total+16
    if prime(q):
        return time,(total-1,2,0),'pair'
    return time,(total-marker(q)-1,marker(q),1),'right'

def run_to(x,elapsed):
    for t,h,s,tape in machine(board,1,entry(*x),elapsed):
        pass
    assert t==elapsed and s==1
    return {i-h for i in tape}

first_seen={}
for t,h,s,tape in machine(board,0,set(),510):
    first_seen.setdefault((s,int(h in tape)),t)
assert len(first_seen)==33 and max(first_seen.values())==first_seen[12,1]==118
assert t==510 and s==1 and {i-h for i in tape}==entry(7,2,0)
print('Blank boot verified in 510 steps. All 33 defined slots seen by step 119.')
totals={'left':0,'pair':0,'right':0}
for p in range(3,13):
    for q in range(3,13):
        for k in range(q-1):
            x=(p,q-k-1,k)
            dt,y,kind=expected(*x)
            actual=run_to(x,dt)
            assert actual==entry(*y),(x,dt,y,kind,actual)
            totals[kind]+=1
print('Direct full-step checks with arbitrary splits:',totals)

x=(7,2,0)
elapsed=510
checkpoints={}
for i in range(121):
    checkpoints[elapsed]=x
    dt,y,kind=expected(*x)
    if i<112:
        assert kind!='right'
    if i==112:
        assert x==(89,8,0) and y==(95,2,1)
        assert run_to(x,dt)==entry(*y)
    if 110<=i<=120:
        print('Arithmetic clock',i,elapsed,x,'sum',sum(x)+1,'branch',kind)
    elapsed+=dt
    x=y


# Direct blank-tape audit through the return to an even row after row 98.
for t,h,s,tape in machine(board,0,set(),max(checkpoints)):
    if t in checkpoints:
        assert s==1 and {i-h for i in tape}==entry(*checkpoints[t])
assert t==max(checkpoints)
print('Checked',len(checkpoints),'blank checkpoints by simulating',t,'steps from A.')
