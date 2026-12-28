"""Independent replay of Split17. Python 3.10+, no third-party modules.

Adapted from GB18FixedTape.Blank, attributed in Accepted.lean to
skayla2007/goldbach-18-blank-halt c5627fe6946be89b01ee2d66e1cf713eb698d798.
The revised split, trial entries and controller use 17 states.
"""
from math import isqrt
# Original Q removed. R becomes Q. O0 is a replaceable hook.
RAW='1RK1RA_0LE0RB_1LB0RC_0RO1LP_0LG---_1LM0RF_1LG0LH_1LH1LI_0RA1RL_0RJ1RQ_1RD1RN_1RF0RL_0LG1RB_0RB0RN_1LL1RM_0LJ1LP_0LP1RC'
def rename():
    rows=RAW.translate(str.maketrans('KA','AK')).split('_')
    rows[0],rows[10]=rows[10],rows[0]
    return '_'.join(rows)
TABLE=rename()
def rows(s):
    return {(chr(i+65),bool(j)):v[j*3:j*3+3]
            for i,v in enumerate(s.split('_')) for j in range(2)}
def pair(p,q):
    return {-p-1,-p}|set(range(1,q+2))
def pp(p,q):
    return set(range(-q-2,-1)) | set(range(-p-q-4,-q-3))
def run(m,state='A',tape=(),limit=100000):
    u=state;h=0;t=set(tape)
    for n in range(limit+1):
        yield n,h,u,t
        v=m[u,h in t]
        if v=='---':return
        w,d,u=v
        assert d in ('L','R')
        (t.add if w=='1' else t.discard)(h)
        h+=1 if d=='R' else -1
def prime(n):
    return n>1 and all(n%d for d in range(2,isqrt(n)+1))
def check_boot():
    m=rows(TABLE)
    expected={
        1143:(9,'B',pair(8,2)),
        1320:(8,'B',pair(7,3)),
        1662:(14,'O',pp(7,3)),
        14609:(1,'E',{-1,0}|set(range(2,30))),
    }
    for n,h,s,t in run(m,limit=14610):
        if n in expected:
            assert (h,s,{i-h for i in t})==expected[n],(n,h,s,t,expected[n])
    assert n==14609 and m[s,h in t]=='---'
    print('boot K (renamed A), B(8,2) after 1143, B(7,3) after 1320, O0 after 1662')
    print('halts at E1 after 14609 moves')
def audit(lim=18):
    print('original K initial, original R renamed Q',RAW)
    print('canonical A initial, B pair, O hook',TABLE)
    check_boot()
    m=rows(TABLE);m['O',False]='---'
    counts=[0,0,0]
    for q in range(2,lim+1):
        for p in range(1,lim+1):
            both=prime(p) and prime(q)
            checked=False
            for n,h,s,t in run(m,'B',pair(p,q)):
                if s=='O'and h not in t:
                    assert both
                    assert {i-h for i in t}==pp(p,q)
                    counts[0]+=1;checked=True;break
                if n and s=='B' and h not in t and {i-h for i in t}==pair(p-1,q+1):
                    assert p>=2 and not both
                    counts[1]+=1;checked=True;break
                if s=='E' and h in t:
                    assert p==1 and n==1
                    counts[2]+=1;checked=True;break
            assert checked,(p,q,n)
    print('through',lim,'PP / descent / boundary',counts)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    audit()
