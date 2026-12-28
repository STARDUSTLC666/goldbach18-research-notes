"""Finite checks of the erase/restore table. No dependence on old source trees."""
TABLE = """
1RP 1LF 0LA 1RG 0LP 1LC 0LF 0RQ 1LB 0LJ 1LQ 0RO
0RO 1RH 0LK 0RI 0LL 0RH 1LP 1LJ 1LM 1RG 1LL 1LC
1LN 1RK 1LK 1RK 0RD 1RR 0RO 1LC 1LE 1RQ --- 1RB
""".split()
def pair(p,q,x):
    return set(range(x,x+p+1))|set(range(x+p+2,x+p+3+q))
def output(q,x):
    return {x-1}|set(range(x+1,x+q+1))

class Run:
    def __init__(self,s,t,x=0):
        self.s,self.t,self.x,self.n=s,t,x,0
        self.erased=set()
    def action(self):
        return TABLE[2*(ord(self.s)-65)+(self.x in self.t)]
    def advance(self):
        w,d,z=self.action()
        assert z!='-'
        if w=='1':
            self.t.add(self.x)
        else:
            if self.x in self.t:self.erased.add(self.x)
            self.t.discard(self.x)
        self.x += 1 if d=='R' else -1
        self.s=z
        self.n+=1
    def until(self,p,q):
        for _ in range(5000):
            self.advance()
            if self.s=='O' and self.t==pair(p,q,self.x):return self.n
            if self.action()=='---':return None
        raise RuntimeError('step budget exceeded')

def verify():
    starter=Run('F',set())
    assert starter.until(2,2)==32
    while starter.action()!='---':
        starter.advance()
        assert starter.n<10000
    assert starter.s=='R' and starter.t==output(16,starter.x)
    print(f'boot=32, halted at H(16) after {starter.n} steps')
    for q in range(2,102):
        unit=Run('O',pair(1,q,0))
        for _ in range(6):unit.advance()
        assert unit.action()=='---' and unit.t==output(q+1,unit.x)
    print('100 unit checks passed')
    S={2,3,5,7}
    for p in range(2,43):
        for q in range(2,43):
            candidate=Run('O',pair(p,q,0))
            a,b=(p+q,2) if p in S and q in S else (p-1,q+1)
            n=candidate.until(a,b)
            assert n is not None
            if (p,q) in {(2,25),(25,3),(2,11),(2,7),(3,7)}:
                print(f'({p},{q}) -> ({a},{b}) in {n} steps')
                if (p,q)==(2,25):
                    print('erased in second block:',sorted(candidate.erased & set(range(4,30))))
    print('41^2 ordered checks passed for the finite filter')
    bad=Run('O',pair(2,11,0))
    assert bad.until(13,2) is None
    assert bad.t==output(13,bad.x)
    print(f'(2,11) halts at H(13) without growth after {bad.n} steps')
if __name__=='__main__':
    verify()
