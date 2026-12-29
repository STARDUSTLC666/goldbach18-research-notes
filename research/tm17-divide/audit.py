"""Finite cross-check in physical tape coordinates. Run with Python 3."""
def parse(code):
    return [[row[:3],row[3:]] for row in code.split()]

prefix = '0LH0RA 0RI0RB 0RC1LH 0LD0LE 1LF1LE 0RG1RB 1RC1RG 1LD1RA '
D = [parse(prefix + last) for last in ['---1LB','0LB---']]
M = parse('1RG1RA 0LI1RB 1RC1LI 0LE0LD 1LE1LF 0RA1RH 0RJ1RI 0RC0RH 0RB1LD 1RJ1RB')
F = parse('1RG1RA 0LI1RB 1RC1LI 0LE0LD 1LE1LF 0RA1RH 0RJ1RC 0RC0RH 0RB1LD 1RJ1RB')
N = parse('1RG1RA 0LI0RB 0RC1LI 0LD0LE 1LE1LF 0RA1RH 1RJ0RJ 1RC0RH 1LD1RB 0RJ0RB')

class TM:
    steps = 0
    def __init__(self,code,tape):
        self.q=self.x=0
        self.tab=code
        self.t=set(tape)
    def conf(self):
        return self.q,{i-self.x for i in self.t}
    def instr(self):
        return self.tab[self.q][self.x in self.t]
    def step(self,count=1):
        for _ in range(count):
            w,a,z=self.instr()
            assert w in '01' and a in 'LR' and z.isalpha()
            (self.t.add if w=='1' else self.t.discard)(self.x)
            self.x+=1 if a=='R' else -1
            self.q=ord(z)-65
        TM.steps+=count
    def drift(self,q,s):
        for _ in range(32):
            assert self.q==q and self.x not in self.t and self.instr()==s
            self.step()

def cost(d,n):
    e=d-1
    t=n-d-1
    return e+4+sum(2*(i+1+e)+9 if i%d==e else
                   2*(i+1+(e-i%d-1))+7 for i in range(t))+t+3

def check(n):
    for d in range(1,n):
        for positive in [0,1]:
            x=TM(D[positive],[-(d+1),-(n+2)])
            x.step(cost(d,n))
            v=x.conf()
            assert x.q==8
            assert (x.instr()=='---') == ((n%d==0)==positive)
            if x.instr()!='---':
                x.step()
                assert x.conf()!=v
                x.step()
                assert x.conf()==v
    h=max(i for i in range(1,n) if n%i==0)
    m=h-1
    clock=n+1+sum(cost(d,n)+d for d in range(h+1,n))+cost(h,n)+1
    for T,q in [(M,8),(F,2),(N,9)]:
        x=TM(T,[n])
        x.step(clock)
        v=x.conf()
        assert v==(q,set(range(m-n-1,-1 if T==N else 0))|set(range(m))), (n,q,v)
        if m==0:
            if T==F: x.drift(2,'1RC')
            elif T==N: x.drift(9,'0RJ')
            else:
                x.step()
                assert x.conf()!=v
                x.step()
                assert x.conf()==v
        elif T==N:
            p=m+cost(h,n)+1
            assert p==(n-h)*(n+6)+2*(n//h-2)
            for _ in range(p-1):
                x.step()
                assert x.q!=9
            x.step()
            assert x.conf()==v
            if n<12: print(f'n={n} divisor={h} first return={p}')
        else:
            x.step(n-m+3)
            x.drift(4,'1LE')

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    for n in range(2,36): check(n)
    print('OK: n=2..35; 1190 two-mark and 102 one-mark runs;',TM.steps,'steps')
