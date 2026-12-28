"""Cross-check the exact table, each blank outcome and the bounded witnesses.
Proof of unbounded claims is in the Lean files."""
import re
from pathlib import Path
from math import isqrt
from collections import Counter
if not __debug__:
    raise RuntimeError('Run with assertions enabled')
src = Path(__file__).parent/'src'
def read(name):
    return (src/(name+'.lean')).read_text()
states='ABCDEFGHIJKLMNOPQ'
def move(code):
    if code in ('none','o'):
        return code
    w,d,q = re.fullmatch(r'some \((true|false),(true|false),(\d+)\)',code).groups()
    return ('1' if w=='true' else '0')+('R' if d=='true' else 'L')+states[int(q)]
action='(o|none|some \\((?:true|false),(?:true|false),\\d+\\))'
rows=re.findall(r'^  \| (?:\d+|_) => \('+action+','+action+r'\)$',read('StrideTrial'),re.M)
assert len(rows)==17
table={(states[s],i):move(x) for s,row in enumerate(rows) for i,x in enumerate(row)}
assert table['J',0]=='o' and table['E',1]=='none'
slots=['none']+[w+d+s for w in '01' for d in 'LR' for s in states]
clocks=[]
for i in range(3):
    body=read('BirthAll').split(f'def lookup{i} :')[1].split('theorem')[0]
    clocks.append({int(k):int(t) for k,t in re.findall(r'\| (\d+) => some (\d+)',body)})
heads={int(s):(int(k),int(t)) for s,k,t in re.findall(
    r'\| (\d+) => \(lookup(\d) \(index o\)\).map \((\d+)\+·\)',read('BirthAll'))}
def time(index,s):
    if s not in heads:
        return None
    k,t=heads[s]
    return t+clocks[k][index] if index in clocks[k] else None
def run(s,j):
    start=s
    cells=set()
    h=0
    for t in range(1101):
        if start=='K' and j=='1RG' and t==383:
            assert s=='B' and {z-h for z in cells}=={-7,-6,1,2,3,4}
        a=table[s,h in cells]
        if a=='o':
            a=j
        if a=='none':
            return t
        w,d,s=a
        (cells.add if w=='1' else cells.discard)(h)
        h+=1 if d=='R' else -1
    return None
stop=[]
for i,j in enumerate(slots):
    for s in range(17):
        t=time(i,s)
        assert run(states[s],j)==t,(i,j,s,t)
        if t is not None:
            stop.append((t,states[s],j))
assert len(stop)==60 and max(stop)==(655,'I','1RP')
print('Blank starts checked through step 1100:',17*len(slots))
print('Halt / continue according to Lean clock:',len(stop),17*len(slots)-len(stop))
print('Starts with finite clocks:',dict(sorted(Counter(s for t,s,j in stop).items())))
print('Maximum time and start:',max(stop))

def prime(n):
    return n>=2 and all(n%k for k in range(2,isqrt(n)+1))
digits=int(re.search(r'(\d+) / \(128\^i\) % 128',read('BirthGoal')).group(1))
for n in range(4,1315,2):
    digits,p=divmod(digits,128)
    assert prime(p) and prime(n-p)
assert not digits
print('Even sums with explicit witnesses through 1314:',656)
