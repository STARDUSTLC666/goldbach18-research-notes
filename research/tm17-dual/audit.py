"""Finite cross-checks only. These numbers are not premises in Lean."""
from pathlib import Path
import re
from math import isqrt
if not __debug__:
    raise RuntimeError("Run with assertions enabled")

spec = "1RK1RA_0LE0RB_1LB0RC_0RO1LP_0LG---_1LM0RF_1LG0LH_1LH1LI_0RA1RL_???1RQ_1RD1RN_1RF0RL_0LG1RB_0RB0RN_0RJ1RM_0LD1LP_???1RC"
def action(a):
    if a[0]=='-':return None
    if a[0]=='?':return 'slot'
    return int(a[0]),1 if a[1]=='R' else -1,ord(a[2])-65

rows=spec.split('_')
table={(s,b):action(r[3*b:3*b+3]) for s,r in enumerate(rows) for b in range(2)}
choices=[None]+[(w,d,s) for w in (0,1) for d in (-1,1) for s in range(17)]
def encode(move,s):
    if move is None:return 'none'
    if move=='slot':return 'o.1' if s==9 else 'o.2'
    w,d,q=move
    return f"some ({str(bool(w)).lower()},{str(d==1).lower()},{q})"
expected='\n'.join(f"  | {s if s<16 else '_'} => ({encode(table[s,0],s)},{encode(table[s,1],s)})" for s in range(17))
assert expected in Path('src/DualBase.lean').read_text()

def run(cells,state,limit):
    tape=set(cells)
    h=0
    for t in range(limit+1):
        yield t,h,state,tape
        move=table[state,h in tape]
        if move is None:return
        w,d,state=move
        (tape.add if w else tape.discard)(h)
        h+=d

def signal(p,q):
    return set(range(-q-3,-2)) | set(range(-p-q-5,-q-4))

def pair(p,q):
    return {-p,-p-1} | set(range(1,q+2))

table[9,0]=action('1LK')
table[16,0]=action('1RA')
for t,h,state,tape in run([],10,237):
    if t in (41,86,153):
        assert state==(9 if t==153 else 1)
        assert {c-h for c in tape}=={41:pair(4,2),86:pair(3,3),153:signal(3,3)}[t]
        print('quick', t, h, chr(65+state))
assert (t,h,state,h in tape)==(237,1,4,True)
assert table[state,1] is None
print('quick',t,h,'E1 halt')
def prime(n):
    return n>=2 and all(n%k for k in range(2,isqrt(n)+1))
encoded=sum(min(p for p in range(2,n) if prime(p) and prime(n-p))*32**i for i,n in enumerate(range(4,479,2)))
assert str(encoded)+' / (32^i)' in Path('src/DualRun.lean').read_text()
print('checked prime witnesses',238)
for t,h,state,tape in run(pair(89,9),1,10_000_000):
    if state in (9,16) and h not in tape:break
assert state==9 and {c-h for c in tape}==signal(79,19)
print('row 98 from (89,9) to (79,19)',t, 'steps')
counts=[0,0,0]
goal=signal(11,3)
for j in choices:
    table[9,0]=j
    for q in choices:
        table[16,0]=q
        for t,h,state,tape in run(signal(7,5),9,20_000):
            if state==9 and len(tape)==16 and h not in tape and {c-h for c in tape}==goal:
                counts[0]+=1
                break
        else:
            counts[1 if table[state,h in tape] is None else 2]+=1
assert sum(counts)==69**2
print('20,000-step test (7,5) to (11,3) reached / halted / undecided', *counts)
