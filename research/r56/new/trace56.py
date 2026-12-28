"""Independent finite checks on the two filters. All statements in Lean are independent of this script."""
def pair(p,q):
    return set(range(p+q+3))-{p+1}

def check(m):
    table="1RP 1LF 0LA 1RG 0LP 1LC 0LF 0RQ 1LB 0LJ 1LQ 0RO 0RO 1RH 0RO 1RI 0LC 1RK 1LP 1LJ 0RO 1RL 0LC 1RM 0RO 1RN 0RO 1RL 0RD 1RR 0RO 1LC 1LE 1RQ --- 1RB".split()
    if m==2: table[25]="1RL"
    def trial(state,marks,goal,target,cap):
        x=0
        for i in range(cap+1):
            op=table[2*(ord(state)-65)+(x in marks)]
            if i and state==goal and {y-x for y in marks}==target:
                assert goal!='R' or op=='---'
                return i
            assert op!='---'
            (marks.add if op[0]=='1' else marks.discard)(x)
            x+=1 if op[1]=='R' else -1
            state=op[2]
        raise ValueError((m,state,x,marks))
    def accept(n):
        return n in (2,3,5) or n>=6 and n%m!=0
    boot=trial("F",set(),"O",pair(2,2),32)
    assert boot==32
    for q in range(32):
        assert trial("O",pair(1,q),"R",{-1}|set(range(1,q+2)),6)==6
    for p in range(2,34):
        for q in range(2,34):
            target=pair(p+q,2) if accept(p) and accept(q) else pair(p-1,q+1)
            trial("O",pair(p,q),"O",target,500)
    print("mod",m,"boot",boot,"unit",32,"pairs",1024)
for mode in (2,3):check(mode)
