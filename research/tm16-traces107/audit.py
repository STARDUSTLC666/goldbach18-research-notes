"""Independent absolute-coordinate simulator for R107. Standard library only."""
from pathlib import Path
from itertools import product
import re
if not __debug__:
    raise RuntimeError("Checks require Python without -O")
root=Path(__file__).resolve().parent
states='ABCDEFGHIJKLMNOP'
raw=(root/'tables.txt').read_text().strip().splitlines()
assert len(raw)==9 and raw[0]==(root/'quick16.txt').read_text().strip()
def parse(x):
    parts=x.split('_')
    assert len(parts)==16 and all(len(row)==6 for row in parts)
    return [(int(a[0]),1 if a[1]=='R' else -1,states.index(a[2]))
            for row in parts for a in (row[:3],row[3:])]
programs=list(map(parse,raw))
rules=(root/'src/Rules107.lean').read_text(encoding='utf8')
word=int(re.search(r'def word : ℕ := (\d+)',rules)[1])
for v,m in enumerate(programs):
    for j,(b,d,s) in enumerate(m):
        old=(word>>(7*j))%128
        if j==31: val=12 if v<2 else 0
        elif v<4: val=old if j!=24 else (29 if v%2 else 18)
        else:
            val={10:53 if v in (6,7) else 60, 11:32 if v in (6,7) else 42 if v==5 else 35,
                 22:28 if v in (6,7) else 21,24:53 if v>=6 else 60,
                 25:35 if v==6 else 42 if v==7 else 32}.get(j,old)
        assert b*32+(d==1)*16+s==val,(v,j)
def graph(m,word):
    s=0
    actions=[]
    for c in word:
        w,d,s=m[2*s+int(c)]
        actions.append((w,d))
    return tuple(actions)
probes=['0010001010','1111001011','1000011010']
assert len({tuple(graph(m,p) for p in probes) for m in programs})==9
print("9 pairwise distinct rooted transition graphs, 3 column probes")

class Runner:
    def __init__(self,v,s=0,marks=()):
        self.v,self.m,self.s,self.h,self.a=v,programs[v],s,0,set(marks)
    def step(self):
        b=self.h in self.a
        w,d,s=self.m[2*self.s+b]
        (self.a.add if w else self.a.discard)(self.h)
        self.s=s
        self.h+=d
        return w,d
    def line(self,n):
        return self.s==6 and len(self.a)==n-2 and self.a==set(range(self.h-(n-5),self.h+2))|{self.h+3}
def text(a):
    return str(a[0])+('R' if a[1]==1 else 'L')

machines=list(map(Runner,range(9)))
sample=(root/'src/Sample107.lean').read_text(encoding='utf8')
digits=int(re.search('⟨230,([0-9]+),',sample)[1])
actions=(root/'actions231.txt').read_text().split()
seen=[set()for _ in range(9)]
assert len(actions)==231
for t in range(400000):
    z=machines[0]
    rd=z.h in z.a
    if t<=230:
        for r in machines:seen[r.v].add((r.s,r.h in r.a))
    base=z.step()
    if t<230:assert (digits>>(4*t))%16==4*rd+2*(base[1]==1)+base[0]
    if t<231:assert text(base)==actions[t]
    for r in machines[1:8]:
        assert r.step()==base,(r.v,t)
        if t==174:assert r.line(8)
    if t<231:
        extra=machines[8].step()
        assert (extra==base)==(t<230)
        if t==230:print(f"Move 231: reference {text(base)}, ninth table {text(extra)}")
assert min(map(len,seen))==32
assert all(r.a==z.a and r.h==z.h for r in machines[:8])
print("Tables 0..7 agree on 400000 blank actions, all 9 tables used all 32 slots by 231 queries")

# Model the two physical entries on a hypothetical exhaustion.
# This exercises a conditional branch, not evidence for a counterexample.
end=[]
for n in range(8,65,2):
    z=Runner(0,12,range(2,n))
    u=Runner(1,12,range(2,n))
    fast=[Runner(v,0,range(2,n)) for v in range(2,8)]
    assert [text(z.step()),text(z.step())]==['0R','0L']
    assert [text(u.step()),text(u.step())]==['0R','1R']
    assert z.s==0 and z.h==0 and z.a==set(range(2,n))
    for j in range(1,1000000):
        a=z.step()
        for r in fast:assert r.step()==a
        if z.line(n+2):
            assert all(r.line(n+2) and r.h==z.h and r.a==z.a for r in fast)
            end.append((n,j+2,j))
            break
    else:raise RuntimeError(n)
print("Synthetic reports, even n=8..64:",len(end),"cases. (n, reference, six variants)",end[0],end[-1])
print("All simulated recoveries save exactly two steps. No claim that a blank report occurs.")

def inspect_marks(v,marks,n):
    z=Runner(v,0,marks)
    return ''.join(str(z.step()[0]) for _ in range(n))

def validate(test,indices,expected):
    labels=[]
    for v in range(8):
        marks=[inspect_marks(v,x,n) for x,n in test]
        bits=''.join(marks[i][k-1] for i,k in indices)
        labels.append(bits)
    for i,j in product(range(8),repeat=2):
        assert (labels[i]==labels[j])==(expected[i]==expected[j])
    print('Probe signatures by model 0..7:',*labels)
groups=[0,1,2,2,4,5,6,6]
validate([([-7,-6,-2,-1],32),([-1],3)],[(0,3),(0,4),(0,31),(0,32),(1,3)],groups)
validate([([-2,-1],4),([-5,-4,0,1],30),([-1],3)],[(0,3),(0,4),(1,29),(1,30),(2,3)],groups)

def earliest(fixed,limit):
    # The two absolute-coordinate simulations have the same head and
    # tape until they print different actions. Only newly visited cells branch.
    def visit(z,u,h,t,a):
        nonlocal best,branches
        while t<best and t<limit:
            if h not in a:
                branches+=1
                for b in (0,1):
                    visit(z,u,h,t,{**a,h:b})
                return
            p=programs[0][2*z+a[h]]
            q=programs[1][2*u+a[h]]
            if p[:2]!=q[:2]:
                best=t+1
                return
            a[h],d,z=p
            u=q[2]
            h+=d
            t+=1
    best,branches=limit+1,0
    visit(0,0,0,0,dict(fixed))
    print('First possible difference between 0 and 1 with',fixed,'at move',best,'branches',branches)
    return best

assert earliest({},30)==30
assert earliest({0:0,-1:1},32)==32


from classify import classify
for i,row in enumerate(raw):
    report=classify(row)
    assert report['model']==i
    if i<8:
        assert report['probe_bits']==['10000','10010','10110','10110','11110','01000','10111','10111'][i]
    for shift in (1,7,13):
        rename=states[shift:]+states[:shift]
        rows=['']*16
        for j,x in enumerate(row.split('_')):
            rows[(j+shift)%16]=x[:2]+rename[states.index(x[2])]+x[3:5]+rename[states.index(x[5])]
        report=classify('_'.join(rows),rename[0])
        assert report['model']==i and report['canonical_A_to_P_map']==rename
assert classify('---'+raw[0][3:])['actual']=='halt'
print('Classifier: 9 originals, 27 renamed tables and an immediate halt passed.')
