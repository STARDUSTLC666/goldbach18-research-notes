"""Certify failed runs for every radius-two case except the ten symbolic families in RADIUS2.md."""
from itertools import product
from split import load,pose,walk
from collections import Counter

moves=[''.join(a) for a in product('01','LR','ABCDEFGHIJKLMNOPQ')]
samples=[(2,2,3,3),(3,3,5,3),(4,4,3,5),(5,3,7,3),(7,9,5,11),(3,9,1,11)]
manual={('M0',j,v)for j,v in [('F1','1LG'),('F1','1RB'),('L1','0RN'),('L1','1LH'),
        ('L0','0LH'),('I1','0LI'),('I1','1RH'),('F1','1RQ'),('G0','0LN'),('G0','1RN')]}
def inspect(t,p,q,u,v):
    seen=set()
    drift={}
    end=pose(u,v)
    for i,k,h,w in walk(t,p,q):
        if (k[0],h,w)==end:return None
        if t[k]=='---':return 'halt'
        key=(k,h,frozenset(w))
        if key in seen:return 'cycle'
        seen.add(key)
        # Retain an earlier frame only while the head never crosses its back edge.
        for prev,x in list(drift.items()):
            if (h-x)*prev[1]<0:del drift[prev]
        d=1 if h>u else -1 if h<u else 0
        if d:
            front=(k,d,tuple(sorted((j-h)*d for j in w if (j-h)*d>=0)))
            if front in drift and drift[front]!=h:return 'drift'
            drift[front]=h
        if i>=480:return None
def tables():
    t=load()
    for h in t:
        if h in ('M0','B0'):
            yield (h,'',''), t|{h:'---'}
        for j in t:
            if j==h or not {'M0','B0'}.intersection([h,j]):continue
            for v in moves:
                if v!=t[j]:yield (h,j,v), t|{h:'---',j:v}
def symbolic_prefix(m):
    t=load()|{'M0':'---',m[1]:m[2]}
    at={'1RQ':25,'0LN':5,'1RN':6}[m[2]]
    for i,j,h,w in walk(t,3,3):
        assert (j[0],h,w)!=pose(5,3)
        if i==at:
            assert j=='M1'
            assert (h,w)=={'1RQ':(6,{0,3,4,5,6,8}),'0LN':(0,{0,3,5,6,7}),
                            '1RN':(3,{0,1,2,3,5,6,7})}[m[2]]
            return
    raise AssertionError
def main():
    totals=Counter()
    pending=set()
    for label,t in tables():
        for case in samples:
            result=inspect(t,*case)
            if result:
                totals[result]+=1
                break
        else:pending.add(label)
    affected=2+2*(33+32)*67
    assert sum(totals.values())+len(pending)==affected
    assert pending==manual, (pending-manual,manual-pending)
    for m in sorted(manual):
        if m[2] in ['1RQ','0LN','1RN']:symbolic_prefix(m)
    print('Unchanged two-cycle at p=1:',34+34*33*67-affected)
    print('Direct finite witnesses:',dict(totals))
    print('Symbolic cases in RADIUS2.md:',len(manual))
    for m in sorted(manual):print(*m)
if __name__=='__main__':main()
