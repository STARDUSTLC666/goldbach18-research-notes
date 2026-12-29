"""Direct 17-state simulation on a finite prefix, separate from the Lean proof."""
from math import isqrt
import argparse

TABLE = "0RA1LM_0RK0RB_1LJ---_0RE1RQ_0RE1RO_0LM0RF_1LG0LH_1LI1LH_0RL1RB_0LJ1RI_0RD1RN_1RF1RL_0LG1RA_0RA0RN_0LP1LO_0LP0LC_0RL0LA"
def prime(n):
    return n >= 2 and all(n%d for d in range(2,isqrt(n)+1))
def mark(n):
    return all(not (prime(p) and prime(n-p)) or prime(p-2) or prime(n-p-2)
               for p in range(2,n//2+1))
def schedule(limit, callback):
    n=6
    while n<=limit:
        yield n
        n += 4 if prime(n+1) or (prime(n+3) and callback(n+4)) else 2
def test(limit,cb):
    table = [((x[0:3]), (x[3:6])) for x in TABLE.split('_')]
    assert len(table)==17
    rows=list(schedule(limit,cb))
    tape={-6,-5,-3,0}
    for n in rows:
        tape.update([n-1,n])
    end = rows[-1]
    # The entry at n=6 has its right pair at absolute cells 5,6.
    y = ''.join(str(int(i in tape)) for i in range(7,min(90,end)+1))
    a=x=t=maximum=0
    found=[]
    for n in rows:
        target=n-6
        while not (a==0 and x==target and x in tape and
                   {i for i in tape if i<=n}=={-6,-5,-3,x,n-1,n}):
            if t>=100_000_000: raise RuntimeError("Simulation cap exceeded")
            assert x<=end, "Read past supplied prefix"
            maximum=max(maximum,x)
            code=table[a][x in tape]
            assert code!='---', (t,x)
            if code[0]=='0':tape.discard(x)
            else:tape.add(x)
            a=ord(code[2])-65
            x += 1 if code[1]=='R' else -1
            t += 1
        found.append((n,t))
    assert [n for n,_ in found]==rows
    print("Callback",cb.__name__)
    print("Tape from cell 7",y)
    print("Rows",rows)
    print("Last row and entry time",found[-1],"max cell read",maximum)
    print("First entries",found[:10])
def never(n): return False
def always(n): return True
if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("limit",type=int,default=100,nargs="?")
    args=parser.parse_args()
    for c in (never,always,mark): test(args.limit,c)
