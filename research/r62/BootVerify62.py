# Reconstruct absolute coordinates independently of Lean.
TABLE = """
1RP 1LF 0LA 1RG 0LP 1LC 0LF 0RQ 1LB 0LJ 1LQ 0RO
0LI 0RH 0LK 0RG 1LI 1RP 1LP 1LJ 1LL 1RN 1LM 1RI
1LK 1RN 0RO 1RN 0RD 1RR 0RO 1LC 1LE 1RQ --- 1RB
""".split()
def pair(p,q):
    return 'O',set(range(p+1))|set(range(p+2,p+q+3))
def trace(start,m,table=TABLE):
    s,t=start
    for n in range(1,m+1):
        a,b,c=table[2*(ord(s)-65)+(0 in t)]
        if c=='-':return
        x=1 if b=='L' else -1
        t={j+x for j in ((t|{0}) if a=='1' else t-{0})}
        s=c
        yield s,t
def w(n):return n==2 or n==3 or n%2!=0 and n%3!=0
def absolute(start,m):
    state,original=start
    head=0
    tape=set(original)
    for i in range(m):
        a,b,c=TABLE[2*(ord(state)-65)+(head in tape)]
        if c=='-':return
        yield i,state,head,head in tape,a=='1'
        (tape.add if a=='1' else tape.discard)(head)
        head+=1 if b=='R' else -1
        state=c

def check():
    assert len(TABLE)==36
    assert list(trace(('F',set()),34))[-1]==pair(2,2)
    for p in range(2,36):
        for q in range(2,36):
            yes=w(p) and w(q)
            expected=pair(p+q,2) if yes else pair(p-1,q+1)
            a=next(i for i,c in enumerate(trace(pair(p,q),500),1) if c==expected)
            if yes:assert a==6*(p+q)+16
    print('boot 34, pair checks',34**2)
    for q in range(2,202):
        for i,state,x,r,v in absolute(pair(2,q),q+7):
            if i>=9:assert (x,r,v)==(i-2,True,False)
    print('absolute erasures q=2..201 PASS')
    for i in range(3):
        q=25+30*i
        a=next(j for j,c in enumerate(trace(pair(2,q),1000),1) if c==pair(q+2,2))
        assert a==178+180*i
        print('from C(2,%d)'%q,'to growth at',a,'erased',q-2)
    times={2850*i*i+5540*i+2596:25+30*i for i in range(4)}
    seen=set()
    for j,c in enumerate(trace(('F',set()),max(times)),1):
        if j in times:
            assert c==pair(times[j],3)
            seen.add(j)
            print('from blank to C(%d,3)'%times[j],j)
    assert seen==set(times)
if __name__=='__main__':check()
