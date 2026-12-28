"""Finite independent checks for the compressed table."""
TABLE = """
--- 1RB 0LF 1RG 0LP 1LC 0LF 0RQ 0RO 0LJ 1LQ 0LD
0RO 0RH 0LK 1RI 0LJ 1RH 1LP 1LJ 1RP 1LL 1RN 1LM
1RN 1LK 0RO 1RN 0RD 1RA 0RO 1LC 1LE 1RQ
""".split()
assert len(TABLE)==34
def pair(p,q):
    return 'O',set(range(p+1))|set(range(p+2,p+q+3))
def trajectory(x,limit):
    for _ in range(limit):
        state,t=x
        w,d,z=TABLE[(ord(state)-65)*2+(0 in t)]
        if z=='-':return
        x=z,{a+(1 if d=='L' else -1) for a in (t|{0} if w=='1' else t-{0})}
        yield x
def check():
    for s in "ABCDEFGHIJKLMNOPQ":
        assert len(list(trajectory((s,set()),16)))<16
        for i in range(-10,11):
            assert len(list(trajectory((s,{i}),29)))<29
    assert list(trajectory(('F',{-3,1}),29))[-1]==pair(2,2)
    assert list(trajectory(('K',{-4,-3,-2}),24))[-1]==pair(2,2)
    prime={2,3,5,7,11,13,17,19,23}
    for q in range(2,25):
        unit=list(trajectory(pair(1,q),9))
        assert len(unit)==8 and unit[-1]==('A',{-1}|set(range(1,q+2)))
        for p in range(2,25):
            tgt=pair(p+q,2) if p in prime and q in prime else pair(p-1,q+1)
            assert tgt in trajectory(pair(p,q),400),(p,q)
    print('17 states, 17 blank examples, 357 singletons, both seeds, 23 unit and 529 pair checks passed')
if __name__=='__main__':check()
