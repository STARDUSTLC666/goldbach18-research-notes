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
        yield i,s,b,h,ones
        w,d,s=T[s,b]
        (ones.add if w else ones.discard)(h)
        h+=d

for a,t in [('D',284),('O',283)]:
    first={}
    for i,s,b,h,tape in run(a,[],285):
        first.setdefault((s,b),i)
    assert len(first)==32 and max(first.values())==first['D',1]==t
    print(a,'last new slot D1 at',t)
for a in set(keys)-{'D','O'}:
    seen=set()
    for i,s,b,h,tape in run(a,[],1000):
        if i<7: seen.add((s,b))
        else: assert (s,b) in seen
print('Remaining 14 starts: no new slot from step 7 to 999.')

# The word test uses control labels alone. The row check uses the whole tape.
letters=[]
rows=[]
for i,s,b,h,tape in run('D',[],250000):
    letters.append(s)
    if s=='M' and b and h+1 not in tape and h+2 in tape and h+3 in tape:
        p=len(tape)-1
        if p>=3 and tape==set(range(h-p+2,h+1))|{h+2,h+3}:
            rows.append((i,p,3))
assert rows[:4]==[(1566,7,3),(2286,9,3),(3816,11,3),(6630,13,3)]
print('Entries with right operand 3',rows)
letters=''.join(letters)
observations=[(a.start(),len(a.group(1))) for a in re.finditer('(?=MNN(B+)M)',letters)]
assert observations[:5]==[(12,1),(64,3),(308,5),(986,7),(2276,7)]
assert [k for _,k in observations]==[1,3,5,7]+list(range(7,7+(len(observations)-4)*2,2))
print('MNN followed by B run and M (time, length)',observations)

# Synthetic inputs for the exit proof, no counterexample assumed.
for n in range(6,202,2):
    seq=''.join(s for _,s,_,_,_ in run('M',range(2,n),n+2))
    assert seq=='MNN'+'B'*(n-2)+'M'
    seq=''.join(s for _,s,_,_,_ in run('M',list(range(2,n-1))+[n,n+1],n+1))
    assert seq=='MNN'+'B'*(n-3)+'M'
print('Synthetic exits verified at each even size from 6 to 200.')
