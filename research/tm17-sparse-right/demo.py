"""Finite cross-check in absolute coordinates. No assumptions for Lean."""
T='0RA0RK_0RB1LE_1LP---_0LJ1RO_1LG---_0RF0LM_0LG1LH_0LI0LH_0RL1RA_0LJ0LC_1RN0RD_1RL1RF_1LG1RB_0RN0RB_0RQ---_0LP1RO_1RB---'
def play(d):
    t=T.split('_')
    t[9]='0'+d+'J0LC'
    a={(chr(65+i),b):s[3*b:3*b+3]for i,s in enumerate(t)for b in range(2)}
    state='B'
    head=0
    marks={-91,-89,0,11,12}
    def go(n):
        nonlocal state,head
        for _ in range(n):
            key=state,head in marks
            assert key not in [('C',True),('O',True),('Q',True)]
            w,m,state=a[key]
            assert m in 'LR'
            (marks.add if w=='1' else marks.discard)(head)
            head+=1 if m=='R' else -1
    if d=='L':
        go(407261)
        assert state=='B' and {i-head for i in marks}=={-90,-88,0,12,13}
        print('J0=0LJ    after 407261   pair(88,10)')
    else:
        go(407587)
        assert a[state,head in marks]=='---' and state=='E' and head in marks
        print('J0=0RJ    after 407587   E reads 1')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    play('L')
    play('R')
