"""Independent numerical replay for a 17-state dual-prime reset.
The adapted table is based on skayla2007's accepted Apache-2.0 submission
in CGandGameEngineLearner/goldbach-proofs, revision
72da4dbca55f66fa6244700cfb5bf848726a9e13. See NOTICE.
The reset and boot differ. The composite branches are not correct.
"""
from math import isqrt

# Unchanged names except original R is now Q. Original Q was removed.
RAW='1RK1RA_0LE0RB_1LB0RC_1RO1RK_0LG---_1LM0RF_1LG0LH_1LH1LI_0RA1RL_0RK1RQ_0RD1RN_1RF0RL_0LG1RB_0RB0RN_1LP1RB_0LJ1LP_0LP1RC'
rows=RAW.translate(str.maketrans('AD','DA')).split('_')
rows[0],rows[3]=rows[3],rows[0]
TABLE='_'.join(rows)
M={chr(i+65)+str(b):r[3*b:3*b+3] for i,r in enumerate(rows)for b in (0,1)}
def pair(p,q):
    return {-p,-p-1}|set(range(1,q+1))
def walk(state,cells,limit):
    t=set(cells)
    h=0
    for n in range(limit+1):
        slot=state+str(int(h in t))
        yield n,h,slot,t
        a=M[slot]
        if a=='---':return
        w,d,state=a
        (t.add if w=='1' else t.discard)(h)
        h+=1 if d=='R' else -1
def prime(n):
    return n>1 and all(n%d for d in range(2,isqrt(n)+1))
def relative(t,h):
    return {i-h for i in t}
def audit(limit=24):
    print('start D, entry B',RAW)
    print('start A, entry B',TABLE)
    used=set()
    for n,h,s,t in walk('A',(),87):
        if n<87:used.add(s)
    assert (n,h,s,relative(t,h))==(87,5,'B0',pair(4,2))
    print('boot 87')
    count=0
    for p in range(2,limit+1):
        for q in range(2,limit+1):
            if not (prime(p) and prime(q)):continue
            arrivals=[]
            for n,h,s,t in walk('B',pair(p,q),8*(p+q)**3):
                if n and s=='B0' and h==q and relative(t,h)==pair(p+q,2):break
                used.add(s)
                if s=='A0':arrivals.append((n,h))
            else:raise AssertionError((p,q,n))
            assert len(arrivals)==2
            assert arrivals[0][1]==0 and arrivals[1][1]==q+1
            assert n-arrivals[1][0]==2*(p+q)+13
            count+=1
    assert not used.intersection({'C0','C1','Q1'})
    print(count,'prime pairs through',limit,'did not use C0, C1 or Q1')
    for p,q,z in [(6,4,1579),(3,9,1474)]:
        for n,h,s,t in walk('B',pair(p,q),z+1):
            assert not (s=='B0' and relative(t,h)==pair(p-1,q+1))
            assert not (s=='B0' and relative(t,h)==pair(p-2,q+2))
        assert n==z and s=='E1' and M[s]=='---'
        print('input',p,q,'halts after',n,'without either descent')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    audit()
