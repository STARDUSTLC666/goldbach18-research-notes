"""Recheck the sparse controller using only the standard library and Zero.py."""
from Zero import bits, compress, core, factor, hit, hit2, pair, run, runall
TABLE=('0RA0RK_0RB1LE_0RC1RJ_0RC1RO_1LG---_0RF0LM_0LG1LH_0LI0LH_'
       '0RL1RA_1LP0LJ_1RN0RD_1RL1RF_1LG1RB_0RN0RB_0RQ1LC_0LP1RO_1RB---')
def rules(t):
    return {chr(i+65)+str(b):row[3*b:3*b+3] for i,row in enumerate(t.split('_')) for b in (0,1)}
def main():
    runall()
    m=rules(TABLE)
    for slot,a in core().items():
        assert m[slot.replace('X','Q')]==a.replace('X','Q')
    counts=[0,0]
    for n in range(2,51):
        a=factor(n)-1
        for k in (2,3,4,7,9,17,89):
            if a:
                i,r=run(m,hit(n,k),lambda l,r,s,t:t=='B1')
                assert i==a+2*n+9 and r==pair(n-1,k+1)
                counts[0]+=1
            i,r=run(m,hit2(k,n),lambda l,r,s,t:t=='B1')
            left='1'+bits(k+1)+'101'+bits(n-2)
            assert i==(a or 2)+2*n+5 and r==compress(left,'100')
            counts[1]+=1
    print('exact marker-shift checks, left / folded right',*counts)
    print('This controller does not solve the blank search.')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    main()
