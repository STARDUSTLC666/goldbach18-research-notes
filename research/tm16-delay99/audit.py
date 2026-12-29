"""Finite cross-check with absolute positions and the numeric transition table."""
from pathlib import Path
base=Path(__file__).resolve().parent.parent/'tm16-local99'
rows=(base/'table0.txt').read_text().strip().split('_')
assert len(rows)==16
state=0
head=0
ones=set()
events=[]
for t in range(250000):
    read=int(head in ones)
    if state==15 and read and head+2 not in ones:
        events.append(t)
        assert head-4 not in ones
    w,d,q=rows[state][3*read:3*read+3]
    if w=='1':ones.add(head)
    else:ones.discard(head)
    head+=1 if d=='R' else -1
    state=ord(q)-65
assert events==[11,24,83]
print('Times matching Q, current=1, right[2]=0 in the first 250000 steps:',events)
