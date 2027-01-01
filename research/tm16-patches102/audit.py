"""Independent direct simulation of the two tables. The exhaustive
neighbourhood counts are experimental, not a general impossibility proof."""
from pathlib import Path
root=Path(__file__).parent
s=(root/'quick.txt').read_text().strip().split('_')
assert len(s)==16
base={chr(65+i)+str(b):row[3*b:3*b+3] for i,row in enumerate(s) for b in (0,1)}
m1=dict(base,A1='1LJ',K1='0LH',E1='---')
m2=dict(base,C1='1LD',D0='1LK',A0='---')

def simulate(m,state,p=1,q=1):
    tape=set(range(1-p,0))|set(range(1,q))
    h=0
    for t in range(5001):
        yield t,state,h,tape
        a=m[state+str(int(h in tape))]
        if a=='---':return
        (tape.add if a[0]=='1' else tape.discard)(h)
        h+=1 if a[1]=='R' else -1
        state=a[2]

def nextline(m,p,q):
    n=p+q+2
    for i,u,h,tape in simulate(m,'C',p,q):
        if u=='G' and tape==set(range(h-n+5,h+2))|{h+3}:
            return i
        if m[u+str(int(h in tape))]=='---':return -i
    return None

for j,m,starts,expect,samples in [
    (1,m1,'ACDM',[686,687,688,688],[300,313,-295,154,233,-273]),
    (2,m2,'D',[482],[233,282,-506,455,349,-77])]:
    times=[]
    for st in starts:
        for t,u,h,tape in simulate(m,st):pass
        assert m[u+str(int(h in tape))]=='---'
        times.append(t)
    print(j,'blank stops',starts,times)
    assert times==expect
    rows=[nextline(m,p,q) for p,q in [(3,3),(4,2),(3,9),(5,3),(3,5),(6,2)]]
    assert rows==samples
    print(j,'local steps, negative for halt',rows)
def prime(n):return n>1 and all(n%a for a in range(2,n))
for n in range(4,1381,2):
    assert any(prime(p) and prime(n-p) for p in range(2,n-1))
print('689 even inputs verified, 4 through 1380')
