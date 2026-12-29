"""Check all seven samples with a separate two-stack simulator."""
from pathlib import Path
from hashlib import sha256
import re
here = Path(__file__).resolve().parent
def decode(table):
    rows = table.split('_')
    return [None if a=='---' else (int(a[0]),a[1]=='R',ord(a[2])-65)
            for r in rows for a in (r[:3],r[3:])]
m18 = decode((here/'table0.txt').read_text().strip())
assert [i for i,a in enumerate(m18) if a is None]==[34]
m17 = [(b,d,6 if q==17 else q) for b,d,q in m18[:34]]
assert m18[35] == m18[13]

def run(table,count):
    left, right, q = [],[],0
    history = []
    for _ in range(count):
        b = right.pop() if right else 0
        w, d, u = table[2*q+b]
        history.append((q,b,w,d))
        if d:
            left.append(w)
        else:
            right.append(w)
            right.append(left.pop() if left else 0)
        q = u
    return history

intervals = [(117,384),(392,563),(907,1065),(1983,2227),(4115,4485),
             (7737,8285),(903,1065)]
samples = (here/'src'/'Samples.lean').read_text()
raw = re.findall(r'def sample([0-9]+) : Sample := ⟨([0-9]+), ([0-9]+), ([0-9]+)⟩',samples)
assert len(raw) == 7
a,b=run(m18,8285),run(m17,8285)
assert [z[1:] for z in a] == [z[1:] for z in b]
for (u,v),row in zip(intervals,raw):
    k,n,data,labels=map(int,row)
    assert n==v-u and intervals[k]==(u,v)
    start=0
    memory={}
    word=[]
    for i,(q,seen,w,d) in enumerate(a[u:v]):
        dig = (data>>(4*i)) & 15
        assert (dig & 1)==w and bool(dig&2)==d
        if start in memory:
            assert dig<8 and (dig>>2) == seen == memory[start]
        else:
            assert dig>=8
        memory[start]=w
        start+=1 if d else -1
        word.append(dig)
    slots={(q,c) for q,c,_,_ in b[u:v]}
    assert len(slots)==34
    anchors = [(labels>>(10*i)) & 1023 for i in range(15)]
    def forced(i,j):
        for k in range(12):
            if max(i,j)+k>=n:return False
            x,y=word[i+k],word[j+k]
            if x>=8 or y>=8 or (x>>2)!=(y>>2):return False
            if x!=y:return True
        return False
    assert all(forced(x,y) for x in anchors for y in anchors if x!=y)
    assert len(set(anchors))==15
    digest=sha256(bytes(x%4 for x in word)).hexdigest()
    print(k,'[%d,%d)'%(u,v),'length',n,'first visits',len(memory),'action SHA256',digest)
print('Finite cross-check passed. The lower bounds use Lean proof terms.')
