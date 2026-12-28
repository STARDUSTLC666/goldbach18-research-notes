"""Check the displayed intermediate configurations in Local17.md."""
from Local17 import TABLE, START, ENTRY, STOP, pair, gate, update, read, run
def seg(x,y):
    return set(range(x,y+1))
def verify(p,q):
    s=p+q
    e=s+2
    a,b,t=update(p,q)
    g=gate(p)
    h=gate(q)
    record={}
    def check(k,state,head,support):
        assert k not in record
        record[k]=(state,head,support)
    left=seg(1,p)|seg(p+2,e)
    if not g:
        m=p+2
    else:
        check(p+2,'D',p+2,seg(1,e))
        main=seg(1,p+1)|seg(p+3,e)
        if not h:
            check(s+4,'G',e+2,main)
            check(s+6,'I',e,main)
            check(s+6+q,'I',p+2,main)
            m=s+q+10
        else:
            check(s+4,'D',e+2,main|{e+1})
            check(s+6,'I',e+2,main|{e+1,e+3})
            check(s+10,'G',e+2,main|{e+2,e+3})
            check(s+13,'M',e-1,(main-{e})|seg(e+1,e+3))
            check(s+13+q,'K',p+1,seg(1,e-1)|seg(e+1,e+3))
    if not (g and h):
        check(m,'G',p+2,left)
        check(m+3,'M',p-1,seg(1,p-1)|seg(p+1,e))
        check(m+p+3,'K',-1,pair(p-1,q+1))
    out=int(b==2)
    check(t,'D',out,{i+out for i in pair(a,b)})
    for k,u,j,tape in run(ENTRY,pair(p,q),t):
        if k in record:
            assert record[k]==(u,j,tape),(p,q,k,record[k],(u,j,tape))
            del record[k]
        if not g:
            assert -1<=j<=p+2
    assert not record
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    seq=' '.join(s+str(int(h in tape)) for n,s,h,tape in run(START,set(),23) if n<23)
    assert seq=='A0 D0 B0 I0 H1 E0 D0 B1 C1 A0 D0 B0 I0 H1 E1 F0 G1 H0 L1 M1 M0 K1 K0'
    print(seq)
    for i in range(2,49):
        for j in range(2,49):
            verify(i,j)
    print('Verified all checkpoints in 2209 runs.')
