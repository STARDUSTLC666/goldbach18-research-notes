"""Independent checks on a sparse, absolute-coordinate tape. No theorem oracle."""
from pathlib import Path
import re

root = Path(__file__).resolve().parent
keys = 'DABEFGHIJKLMNOPQ'
bits = {'false': '0', 'true': '1'}
entries = re.findall(r'^  \| ([A-Q]), (true|false) => some \((true|false),(true|false),([A-Q])\)$',
                     (root/'src/Observe.lean').read_text(), flags=re.M)
assert len(entries) == 32 and len(keys) == 16
T = {(s, int(bits[r])): (int(bits[w]), 1 if d=='true' else -1, t)
     for s,r,w,d,t in entries}
def action(s,b):
    w,d,t=T[s,b]
    return str(w)+('R' if d>0 else 'L')+chr(65+keys.index(t))
assert (root/'table0.txt').read_text().strip() == '_'.join(action(s,0)+action(s,1) for s in keys)
def run(s,tape,count):
    h=0
    ones=set(tape)
    for i in range(count):
        b=int(h in ones)
        yield i,s,b,h,ones.copy()
        w,d,s=T[s,b]
        (ones.add if w else ones.discard)(h)
        h+=d

def signal(s,b,h,tape):
    return s=='Q' and b and h-4 in tape and h+2 not in tape

for a,t in [('D',164),('O',163),('B',165),('M',164)]:
    first={}
    for i,s,b,h,tape in run(a,[],166):
        first.setdefault((s,b),i)
    assert len(first)==32 and max(first.values())==first['B',1]==t
    print(a,'last new slot B1 at',t)
for a in set(keys)-set('DOBM'):
    seen=set()
    for i,s,b,h,tape in run(a,[],1000):
        if i<=7: seen.add((s,b))
        else: assert (s,b) in seen
print('Remaining 12 starts have no new slot after time 7 through 999.')

def row(tape,h,p,q):
    return tape == set(range(h-p+2,h+1))|set(range(h+2,h+q+1))
visits={}
rows=[]
for i,s,b,h,tape in run('D',[],250000):
    assert not signal(s,b,h,tape)
    if i in (25,84,133,236):
        p,q={25:(2,2),84:(4,2),133:(3,3),236:(4,4)}[i]
        assert s=='M' and row(tape,h,p,q)
    if s=='M' and b and h+1 not in tape and h+4 in tape:
        p=len(tape)-2
        if p>=4 and p%2==0 and row(tape,h,p,4):
            rows.append((i,p,4))
    if i in (83,202,450,855,1043):
        assert s=='Q'
        visits[i]={x-h for x in tape}
assert rows[:4]==[(236,4,4),(492,6,4),(1044,8,4),(2198,10,4)]
assert [p for _,p,_ in rows]==list(range(4,4+len(rows)*2,2))
print('Even rows starting with right operand 4',rows)
# All positions outside this finite union have zero everywhere.
goal=set(range(-6,2))
domain=goal.union(*visits.values())|{100}
for a in domain:
    for b in domain:
        assert any((a in tape)==(a in goal) and (b in tape)==(b in goal)
                   for tape in visits.values())
print('Two-probe collisions for nominal output 8, visits',sorted(visits))
for d in range(4,867):
    n=d+(26 if d%2==0 else 9)
    for q in range(3,n-2,2):
        p=n-q
        if p in (9,25,27):continue
        assert q-1!=d and q+1!=d and d<=n-2
print('Checked phase gaps at distances 4 to 866.')

# Artificial exit inputs are local tests only. No bad number is assumed.
for n in range(8,402,2):
    for normal in (False,True):
        initial=(set(range(2,n-1))|{n,n+1}) if normal else set(range(2,n))
        hits=[]
        for i,s,b,h,tape in run('M',initial,n+10-int(normal)):
            if signal(s,b,h,tape):hits.append(i)
        assert s=='Q' and b
        if normal:
            assert not hits and {x-h for x in tape}==set(range(3-n,4))
        else:
            assert hits==[i] and {x-h for x in tape}==set(range(2-n,2))
print('Both synthetic exits verified at every even size 8 to 400.')
