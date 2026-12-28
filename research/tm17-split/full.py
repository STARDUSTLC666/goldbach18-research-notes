from AuditSplit import *
from collections import Counter
ops=[str(w)+d+chr(65+j)for w in [0,1]for d in 'LR'for j in range(17)]
finite={}; other=[]
for e in ops:
    m=rows(RAW);m['O',False]=e;seen={};ov=[];tr=[]
    for n,h,s,t in run(m,'O',pp(7,5),16000):
        tr.append((h,s,frozenset(t)))
        if s=='E' and h in t:why='halt';break
        if s=='J' and h>max(t,default=h-1):why='drift';break
        if s=='O' and h not in t:
            v=frozenset(j-h for j in t)
            if v==pp(11,3):raise ValueError(e)
            if v in seen:why='cycle';break
            if len(t)>37 or abs(h)>40:why='other';break
            seen[v]=n;ov.append(n)
    else:why='other'
    if why in ['halt','drift']:finite[e]=(tr,ov,why)
    else:other.append(e)
if __name__=='__main__':
    ct=Counter();graph=set();ends=set()
    for e,(tr,ov,why)in finite.items():
        for n in ov:
            h,s,t=tr[n];v=frozenset(j-h for j in t)
            ct[next(iter(v^pp(11,3)))]+=1
        graph.update(tr);ends.add(tr[-1])
    print(len(finite),len(graph),len(ends),min(k[0]for k in graph),max(k[0]for k in graph),ct)
    print(' '.join(other))
