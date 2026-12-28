"""Exact finite replay of a 17-state candidate with full left descent.
The right-composite branch leaves a spurious 01 and causes a false halt.
Trial states come from the blank-tape construction by skayla2007
(CGandGameEngineLearner/goldbach-proofs 72da4dbca55f66fa6244700cfb5bf848726a9e13,
Apache-2.0). See NOTICE for further provenance.
The control states and the checks here are independent of external files.
"""
from math import isqrt

TABLE='1RK1RA_0LE0RB_0LJ1LC_1RO0RO_0LG---_1LM0RF_1LG0LH_1LH1LI_0RA1RL_0RJ1RO_0RD1RN_1RF0RL_0LG1RB_0RB0RN_1LP1LQ_0LC1LP_0LA1RM'
ACTIONS={chr(65+i)+str(b):r[3*b:3*b+3] for i,r in enumerate(TABLE.split('_')) for b in (0,1)}
def tape(pattern):
    L,R=pattern.split('|')
    return frozenset(i-len(L) for i,c in enumerate(L+R) if c=='1')
def trial(n,d,q):
    return tape('1'*(n+1-d)+'0'*d+'|0'+'1'*q)
def hit(n,d,q):
    return tape('1'*(n+1-d)+'0|'+'1'*(d-1)+'0'+'1'*q)
def reported(p,q):
    return tape('1'*p+'0'+'1'*q+'0|0')
def replay(state,cells,limit):
    t=set(cells)
    h=0
    for i in range(limit+1):
        slot=state+str(int(h in t))
        yield i,h,slot,t
        a=ACTIONS[slot]
        if a=='---':return
        w,d,state=a
        (t.add if w=='1'else t.discard)(h)
        h+=1 if d=='R' else -1
def after(state,cells,k):
    for i,h,a,t in replay(state,cells,k):pass
    assert i==k
    return h,a,frozenset(x-h for x in t)
def prime(n):
    return n>=2 and all(n%k for k in range(2,isqrt(n)+1))
def pair(p,q):
    return trial(p,p-1,q)
def right(p,q,d):
    return tape('1'*p+'0'+'1'*(q+1-d)+'0|'+'1'*(d-1)+'0')
def rt(p,q):
    return tape('1'*p+'0'+'11'+'0'*(q-1)+'|0')
def carry(p,q):
    return tape('11'+'0'*(p-2)+'|0'+'1'*q+'01')
def local(limit=32):
    print('start A entry B',TABLE)
    assert after('A',(),69)==(3,'B0',pair(2,2))
    print('boot 69')
    for p in range(2,limit+1):
        for q in range(2,limit+1):
            assert after('D',hit(p,1,q),q+3)==(q+1,'B0',rt(p,q))
            assert after('D',right(p,q,1),2*(p+q)+15)==(-1,'B0',pair(p+q,2))
    print('left prime and double-prime reset checks through',limit)
    for n in range(4,limit+1):
        for d in range(2,n):
            for q in (2,3,9):
                k=5*(d-2)+2*n+12
                assert after('D',hit(n,d,q),k)==(d-2,'B0',pair(n-1,q+1))
            for p in (3,5,89):
                k=5*(d-2)+2*p+n+11
                assert after('D',right(p,n,d),k)==(-n+d-3,'B0',carry(p,n))
    print('left composite and defective right composite checks through',limit)
def witness():
    seen=[]
    found=False
    bad=right(89,9,3)
    for i,h,a,t in replay('A',(),30000000):
        if i<69:continue
        if found:
            if i==13523399:assert h==89 and a=='B0' and frozenset(x-h for x in t)==carry(89,9)
            continue
        if a=='D0' and max(t)<h:
            rel=frozenset(x-h for x in t)
            p,q=map(len,''.join('1'if k in rel else '0'for k in range(min(rel),-1)).split('0'))
            assert rel==reported(p,q) and p+q==2*len(seen)+4 and prime(p) and prime(q)
            seen.append((i,p,q))
        if a=='D1' and len(t)==98 and frozenset(x-h for x in t)==bad:
            print('right composite 89,9 with divisor 3 at',i,'head',h)
            assert len(seen)==47 and seen[-1][1]+seen[-1][2]==96
            print('all good reports through 96',seen)
            k=5+2*89+9+11
            assert after('D',bad,k)==(-9,'B0',carry(89,9))
            print('extra 01 at',i+k,'head',h-9)
            assert i==13523196 and h==98
            found=True
    assert found and (i,h,a)==(18641697,103,'E1')
    assert frozenset(x-h for x in t)==tape('1'*89+'0'+'1'*11+'01|1')
    print('halt after',i,'transitions at',a,'head',h)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    local()
    witness()
