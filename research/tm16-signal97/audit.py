"""Cross-check machine encodings on an absolute binary tape. Finite tests only."""
import hashlib
import re
from pathlib import Path
from collections import Counter
from certificates import trace, here
official=(here/'src/TmGoldbach17BlankSearch.lean').read_bytes()
assert hashlib.sha1(b'blob '+str(len(official)).encode()+b'\0'+official).hexdigest()=='b7a5fad5d074f55ffd3ce660bde947035b75b5b6'
table=(here/'table0.txt').read_text().strip()
source=(here/'src/Maximum.lean').read_text()
def extract(name):
    body=source.split('def '+name+' : Machine ')[1].split('\n\n')[0]
    result=[]
    for s in body.splitlines()[1:]:
        moves=re.findall(r'(none)|\((true|false),(true|false),([0-9]+)\)',s)
        assert len(moves)==2
        result.append(''.join('---' if stop else str(int(w=='true'))+'LR'[d=='true']+chr(65+int(i)) for stop,w,d,i in moves))
    return '_'.join(result)
assert table==extract('quotient16')
ref=extract('ref')
shortRows=table.split('_')
assert len(shortRows)==16 and '-' not in table
s0,word0=trace(ref,0,205)
s1,word1=trace(table,0,205)
assert word0==word1
assert s1==[i if i<14 else 2 if i==14 else i-1 for i in s0]
print('The 16-state table agrees with the listed source on 205 writes and moves.')
slots={}
for t,(state,v) in enumerate(zip(s1,word1)):
    slots.setdefault((state,v//4),t)
assert len(slots)==32 and max(slots.values())==189
for i in range(16):
    print('state',i,'first reads 0 and 1 at',slots[i,0],slots[i,1])
# Exercise the external test on both head values and left-neighbour values.
for b in [0,1]:
    for left in [0,1]:
        w={j for j,v in [(0,b),(-1,left)] if v}
        h=0;s=15
        for _ in range(2):
            k=3*(h in w);act=shortRows[s][k:k+3]
            (w.add if act[0]=='1' else w.discard)(h)
            h+=1 if act[1]=='R' else -1
            s=ord(act[2])-65
        assert (s==0)==(b==1 and left==0)
print('Both forms of the external signal agree in all four local cases.')
cases=(here/'tables203.txt').read_text().splitlines()
times=[]
for row in cases:
    s,d=trace(row,6,203)
    assert d==word0[:203]
    w=set();h=0;x=6;times.append(None)
    for t in range(580):
        k=3*(h in w);act=row.split('_')[x][k:k+3]
        if act=='---':
            times[-1]=t
            break
        (w.add if act[0]=='1' else w.discard)(h)
        h+=1 if act[1]=='R' else -1
        x=ord(act[2])-65
assert Counter(times)=={203:4,204:4,208:4,237:2,444:2,None:8}
print('Stops before step 580. None denotes no stop observed within this finite window.')
print(Counter(times))
