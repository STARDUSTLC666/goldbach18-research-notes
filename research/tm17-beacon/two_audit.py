"""Finite absolute-coordinate examples for the unchanged Beacon17 table."""
from math import isqrt

if not __debug__:
    raise RuntimeError("Assertions are required.")
machine = "0RK0RA_0RB1LM_1LJ---_0RE1RQ_0RE1RO_0LM0RF_1LG0LH_1LI1LH_0RL1RA_0LJ1RI_0RD1RN_1RF1RL_0LG1RB_0RB0RN_0LP1LO_0LP0LC_0RL0LB"
rows = {}
for s, row in zip("ABCDEFGHIJKLMNOPQ", machine.split('_'), strict=True):
    for b in (0, 1):
        w, d, t = row[b*3:b*3+3]
        rows[s,b] = (w=='1',1 if d=='R' else -1,t)

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def pair(p, q, x=0, k=0):
    return {x-p-3,x-p-2,x-p,x}|set(range(x+q+2,x+q+4+2*k))

def run(p, q, k):
    x,s,c = 0,'B',pair(p,q,k=k)
    n = p+q
    check = 0
    for t in range(100_000_000):
        if s=='B' and x==2*check and c==pair(n+2*check-3,3,x,k-check):
            print(f'{n} row {n+2*check} reached in {t} moves')
            if check==k:
                return
            assert not prime(n+2*check+1)
            check += 1
        w,d,s = rows[s,x in c]
        if s=='-':
            assert p==2 and not prime(q)
            print(f'({p},{q}) halt at C1 after {t} moves')
            return
        (c.add if w else c.discard)(x)
        x += d
    raise AssertionError("Move limit exceeded.")

run(2,4,2)
run(5,3,1)
run(21,3,2)
run(111,3,6)
