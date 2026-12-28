"""Compare all predictions with the independent absolute-tape log.
The finite simulation by itself does not establish infinite runs."""
from cases import find
from pathlib import Path
from itertools import product
from collections import Counter
from functools import lru_cache
states='ABCDEFGHIJKLMNOPQ'
moves=['---']+[''.join(m) for m in product('01','LR',states)]
assert len(moves)==len(set(moves))==69
@lru_cache(None)
def predict(m,s):
    if s in 'AO':
        ret=predict(m,{'A':'I','O':'D'}[s])
        if ret is not None: assert ret>0; return ret-1
        return None
    if s not in 'DIKQ': return None
    if m=='---':return {'D':2,'I':5,'K':3,'Q':0}[s]
    tag,t,*_=find(s,m)+(None,)
    return t if tag=='halt' else None
finite={}
for line in Path('logs/probe.log').read_text().splitlines():
    if not line.startswith('stop '):continue
    _,m,s,t=line.split()
    assert m in moves and s in states and (m,s) not in finite
    finite[m,s]=int(t)
clock={(m,s):predict(m,s) for m in moves for s in states}
assert len(clock)==1173
assert all(finite.get(key)==t for key,t in clock.items())
assert len(finite)==53 and max(finite.values())==1509
assert [key for key,t in clock.items() if t==1509]==[('0RG','K')]
print('1173 matches with the finite log. Stopped within the horizon:',len(finite))
print('Last stop at 1509, K with 0RG')
print('Stop histogram (time, count)',sorted(Counter(finite.values()).items()))
for s in states:
    ts=[(m,t) for (m,start),t in clock.items() if s==start and t is not None]
    print(s,'stops',len(ts),'latest',max([t for _,t in ts],default=None))
