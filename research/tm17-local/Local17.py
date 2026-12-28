"""Independent replay of a 17-state machine for the mod-6 relaxation.
No third-party dependencies. Python 3.10+ with assertions enabled.
"""
from math import isqrt

# In the construction names D starts on a blank tape, A handles pairs, C halts.
RAW='0RB0RB_1LI1RC_---1RD_1RA1RE_1RA1RF_0RG1RJ_0LL1LH_1LL0LE_1LH1LI_1RA1RN_0RA1LK_0LI0LM_1LK1LM_0RG1RO_1RA1RP_0RG1RQ_0RG1RF'
def canonical():
    swap=str.maketrans('DA','AD')
    rows=RAW.translate(swap).split('_')
    rows[0],rows[3]=rows[3],rows[0]
    return '_'.join(rows)
TABLE=canonical()
START,ENTRY,STOP='ADC'
def read(s,b):
    v=TABLE.split('_')[ord(s)-65]
    return v[3:] if b else v[:3]
def pair(p,q):
    return set(range(p+1))|set(range(p+2,p+q+3))
def output(n):
    return {-1}|set(range(1,n+1))
def run(s,cells,budget):
    tape=set(cells)
    h=0
    for n in range(budget+1):
        yield n,s,h,tape
        if n==budget:return
        word=read(s,h in tape)
        if word=='---':return
        w,d,s=word
        (tape.add if w=='1' else tape.discard)(h)
        h+=1 if d=='R' else -1
def replay(s,tape,budget,target,head,out):
    for last in run(s,tape,budget):pass
    n,v,h,cells=last
    assert (n,v,h)==(budget,target,head)
    assert {i-h for i in cells}==out
def gate(n):
    return n in (2,3) or n%6 in (1,5)
def prime(n):
    return n>1 and all(n%d for d in range(2,isqrt(n)+1))
def update(p,q):
    a=gate(p)
    if a and gate(q):return p+q,2,2*(p+q)+15
    return p-1,q+1,2*(p+q)+14 if a else 2*p+6

def audit(limit=48):
    assert len(TABLE.split('_'))==17
    assert read(STOP,False)=='---'
    replay(START,set(),23,ENTRY,-1,pair(2,2))
    print('start A, entry D, stop C',TABLE)
    print('boot 23')
    for q in range(2,limit+1):
        replay(ENTRY,pair(1,q),2,STOP,2,output(q+1))
    for n in range(2,limit+1):
        if prime(n):assert gate(n)
        if n<=24:assert gate(n)==prime(n)
    exact=0
    for p in range(2,limit+1):
        for q in range(2,limit+1):
            a,b,t=update(p,q)
            replay(ENTRY,pair(p,q),t,ENTRY,int(b==2),pair(a,b))
            if max(p,q)<=24:
                assert (a,b)==((p+q,2) if prime(p) and prime(q) else (p-1,q+1))
                exact+=1
    print('unit inputs',limit-1,'mod-6 ordered pairs',(limit-1)**2,'original pairs through 24',exact)
    for q in range(2,limit+1):
        assert max(h for _,_,h,_ in run(ENTRY,pair(4,q),14))==6
    print('left rejection reads at most cell p+2 for p=4, q in 2..',limit)
    print('C(3,4)',update(3,4),'C(2,5)',update(2,5),'C(4,2)',update(4,2))
    for n,s,h,cells in run(ENTRY,pair(25,2),3000):
        if s==ENTRY:
            assert {i-h for i in cells}!=pair(24,3)
    assert n<3000 and s==STOP and {i-h for i in cells}==output(29)
    print('C(25,2) misses C(24,3), halts at H(29) after',n)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    audit()
