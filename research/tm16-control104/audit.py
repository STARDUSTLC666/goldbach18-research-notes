"""Absolute-head implementation. Does not depend on the proof generator."""
from pathlib import Path
import re

root = Path(__file__).resolve().parent
original = (root/'quick.txt').read_text().strip().split('_')
assert len(original)==16 and all(len(row)==6 for row in original)

def variant(twin, n0):
    out = {}
    for q,row in enumerate(original):
        for b in (0,1):
            i = 3 * (b ^ (twin and q in (1,11)))
            w,d,s = row[i:i+3]
            flip = (twin and ((q==6 and b==0) or q==7)) or (n0 and q==13 and b==0)
            out[q,b] = int(w)^flip, d, ord(s)-65
    return out

def serial(tab):
    return '_'.join(''.join(f'{w}{d}{chr(s+65)}' for w,d,s in (tab[q,0],tab[q,1])) for q in range(16))

def run(tab,n):
    tape = {}
    state = head = 0
    for i in range(n):
        b = tape.get(head,0)
        if (state,b) not in tab:
            return
        w,d,s = tab[state,b]
        yield (state,head,b,w,d,s,frozenset(j for j in tape if tape[j]) if state==12 else None)
        tape[head]=w
        head += 1 if d=='R' else -1
        state=s

tabs = [variant(t,d) for d in (False,True) for t in (False,True)]
assert serial(tabs[0])=='_'.join(original)

lean=(root/'src/StreamSim.lean').read_text()
pairs=re.findall(r'\| (\d+|_) => if b then \((true|false), (true|false), (\d+)\) else \((true|false), (true|false), (\d+)\)',lean.split('def go (')[0])
assert len(pairs)==16
for i,(q,w,d,s,x,e,r) in enumerate(pairs):
    assert q==str(i) or (q=='_' and i==15)
    assert tabs[0][i,1]==(int(w=='true'),'R' if d=='true' else 'L',int(s))
    assert tabs[0][i,0]==(int(x=='true'),'R' if e=='true' else 'L',int(r))
assert len(set(map(serial,tabs)))==4
for t in tabs: print(serial(t))
ref = list(run(tabs[0],193))
prev = []
last = {}
for i,(_,x,*_) in enumerate(ref[:186]):
    prev.append(last.get(x,186+i))
    last[x] = i
src=(root/'src/MapRules.lean').read_text()
def check(key,width,values):
    m = re.search(r'def '+key+r' \(i : ℕ\) := \((\d+) >>>',src)
    assert m and int(m[1])==sum(v<<(i*width) for i,v in enumerate(values)), key
check('role',4,[e[0] for e in ref[:187]])
check('place',6,[e[1]+24 for e in ref[:187]])
check('prev',9,prev)
check('move',1,[e[4]=='R' for e in ref[:186]])
check('read0',1,[e[2] for e in ref[:186]])
check('ink0',1,[e[3] for e in ref[:186]])
print('All six packed arrays match the absolute-head implementation.')
missing = dict(tabs[0])
del missing[13,0]
assert len(list(run(missing,192)))==185
print('Deleting N0 first stops at t=185.')
def same(a,b):
    return a[:2]==b[:2] and a[4:6]==b[4:6]
for t in tabs[2:]:
    new = list(run(t,193))
    assert next(i for i in range(192) if not same(ref[i],new[i]))==191
    assert new[192][0]!=ref[192][0]
print('The two N0 variants first change controller after 192 steps.')
n = 200000
at_m = 0
for i,(a,b) in enumerate(zip(run(tabs[0],n),run(tabs[1],n))):
    assert same(a,b) and a[6]==b[6]
    at_m += a[0]==12
assert i+1==n
print(f'Twin matches controller, position and direction for {n} steps. Checked full M tapes {at_m} times.')
