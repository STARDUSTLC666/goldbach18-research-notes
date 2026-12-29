"""Direct 17-state simulation on a finite prefix, separate from the Lean proof."""
from math import isqrt
import argparse

TABLE = "0LM1RA_1RB1RK_---0LJ_0RQ1RE_0RO1RE_1RF1LM_1LH0LG_0LH0LI_0RB1RL_0RI1LJ_0RN1RD_0RL0RF_0RA1LG_1RN1RA_0LO1LP_1LC1LP_1LA1RL"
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
    tape={-4,-2,-1,1,2,3,4}
    skips = 0
    for n,nextn in zip(rows,rows[1:]):
        if nextn==n+4:
            tape.add(n+2)
            skips += 1
            if not prime(n+1): tape.add(n+1)
    count=len(tape)-7
    assert skips <= count < 2*skips or skips == 0
    if cb is never: assert count==skips
    end=rows[-1]
    y = ''.join(str(int(i in tape)) for i in range(7,min(90,end)+1))
    a=x=t=maximum=0
    found=[]
    for k,n in enumerate(rows):
        target=n-6-int(k>0 and prime(rows[k-1]+1))
        expected=set(range(-6,n+1))-{-6,-5,-3,target,n-1,n}
        while not (a==0 and x==target and x not in tape and
                   {i for i in tape if i<=n}==expected):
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
    print("Marks through last row after header", count, "previously",2*skips)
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
