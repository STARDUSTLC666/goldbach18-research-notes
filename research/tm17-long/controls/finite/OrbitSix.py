"""Transport the finite Long17 checks along all controller relabelings."""
from collections import Counter
from itertools import permutations
from math import comb
from pathlib import Path
from Long17 import ACTIONS

labels='CJOPQ'
order='CDJOPQ'
slots=[s+b for s in order for b in '01']
def tuple0(m):
    return tuple(m[j]for j in slots)
def orbit(m):
    tables=set()
    for p in permutations(labels):
        tr=str.maketrans(labels,''.join(p))
        mm={k.translate(tr):v.translate(tr) for k,v in m.items()}
        assert all(mm[k]==v for k,v in ACTIONS.items()if k not in slots)
        tables.add(tuple0(mm))
    return tables
def dist(a,b):
    return sum(x!=y for x,y in zip(a,b))
def lens(c):
    total=0
    for j in range(13-c):
        for a in range(c+1):
            for b in range(c+1-a):
                e=c-a-b
                if max(a,b)+e+j<=6:
                    total+=comb(12-c,j)*68**j*comb(c,a)*comb(c-a,b)*67**e
    return total
def audit():
    centers=sorted(orbit(ACTIONS))
    hist=Counter(dist(x,y)for pos,x in enumerate(centers)for y in centers[pos+1:])
    print('centers',len(centers),'pair histogram',sorted(hist.items()))
    assert lens(0)==92515722592593
    hi=len(centers)*lens(0)
    lo=hi-sum(n*lens(c)for c,n in hist.items())
    print('distinct finite tests lower and upper bounds',lo,hi)
    seen={}
    classes=Counter()
    full=set()
    raw=(Path(__file__).with_name('expected') / 'neighborSix.log').read_text().splitlines()
    assert len(raw)==26
    for line in raw:
        before,t=line.split('after ')
        steps=int(t.split()[0])
        m=ACTIONS|dict(x.split('=')for x in before.split())
        assert dist(tuple0(m),tuple0(ACTIONS))<=6
        full.add(tuple0(m))
        for key in orbit(m):
            assert key not in seen or seen[key]==steps
            seen[key]=steps
        classes[min(orbit(m))]+=1
    assert len(full)==26
    assert {k for k in seen if dist(k,tuple0(ACTIONS))<=6}==full
    print('isomorphism classes',len(classes),'multiplicities',sorted(classes.values()))
    print('labeled survivors',len(seen),'halt distribution',sorted(Counter(seen.values()).items()))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    audit()
