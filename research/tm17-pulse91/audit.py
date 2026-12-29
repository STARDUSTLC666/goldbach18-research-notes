"""Independent simulation. Python 3.9+. No transition is skipped."""
from pathlib import Path
root = Path(__file__).resolve().parent

def load(name):
    text = (root / name).read_text(encoding='utf-8').strip().split('_')
    assert len(text) == 17
    return {chr(65+i)+str(b):u[3*b:3*b+3] for i,u in enumerate(text) for b in (0,1)}

relay = load('relay.txt')
spark = load('spark.txt')
redirect = dict(relay,A0='1RD')
fill = dict(relay,D0='1RD')
changed = sorted(k for k in spark if spark[k]!=relay[k])
assert changed == 'A0 A1 F0 F1 G0 G1 H0 H1 K0 K1 L0 L1 M0 N0 N1'.split()
print('Spark to Relay:',len(changed),'slots')
for k in changed:
    print(k,spark[k],relay[k])
print('Single exceptional move at t=10:',relay['A0'],redirect['A0'])
print('First 11 moves from D:',fill['D0'],'then',relay['D0'])

class Tape:
    def __init__(self,s='A',marks=()):
        self.s,self.h,self.w = s,0,set(marks)
    def key(self):
        return self.s,frozenset(x-self.h for x in self.w)
    def step(self,table):
        op = table[self.s+str(int(self.h in self.w))]
        (self.w.add if op[0]=='1' else self.w.discard)(self.h)
        self.h += 1 if op[1]=='R' else -1
        self.s = op[2]

def pair(p,q):
    return 'P',frozenset(range(-p,1)) | frozenset(range(2,q+3))

def seed(p):
    return 'P',frozenset(range(1,p+2)) | {p+3,p+4}

a,b,c=Tape(),Tape('D'),Tape(marks=(9,10))
seen=set()
for i in range(20001):
    x=a.key()
    assert x not in seen
    seen.add(x)
    if i>=11:
        assert x==b.key()==c.key()
    if i in (10,11,15,399):
        print('Pulse',i,x[0],sorted(x[1]))
    if i==15: assert x==pair(9,1)
    if i==399: assert x==pair(7,3)
    a.step(redirect if i==10 else relay)
    b.step(fill if i<11 else relay)
    c.step(relay)
print('Both post-change tails match Relay twin-mark trajectory from 11 to 20000.')

v=Tape()
index=0
for i in range(100000):
    if v.s=='P' and v.h==-1 and len(v.w)>0 and -1 not in v.w:
        k=index//2
        p=8*k+5*(index%2)
        if v.key()==seed(p):
            print('Spark',i,'seed',p,1)
            index+=1
            if i==2211:assert p==21
            if index>=16:break
    v.step(spark)
assert index==16
u=Tape()
for _ in range(2211):u.step(spark)
assert u.key()==seed(21)
for i in range(10000):
    if u.key()==pair(19,3):
        print('External switch at 2211. Relay moves:',i,'total:',2211+i,'pair 19 3')
        break
    u.step(relay)
else: raise AssertionError('missing row 22')
