"""Identify finite certificates of drift and short halts from the four starts."""
from collections import Counter
from pathlib import Path
from itertools import product
base = Path('../tm17-recover/label.txt').read_text().strip().split('_')
def enum():
 for s,w,d,k in product('DIKQ','01','LR','ABCDEFGHIJKLMNOPQ'):
    yield s,w+d+k

def find(start,slot):
    table=base[:];table[-1]=slot+table[-1][3:]
    state=start; L=R=''; b='0'; h=0
    history=[]
    for t in range(1600):
        if t<180:
            for i in range(t-1,-1,-1):
                x,c,l,r,a=history[i]
                if state!=x or c!=b:continue
                for forward in [True,False]:
                    trail=(l,r)[not forward];front=(r,l)[not forward]
                    new=(L,R)[not forward];other=(R,L)[not forward]
                    if front!=other or len(new)<len(trail) or not new.endswith(trail):continue
                    need=max(((a-e if forward else e-a)for *_,e in history[i:]),default=0)
                    if need<=len(trail) and new[:need]==trail[:need]:
                        return ('ray',i,t-i,forward,need)
            history.append((state,b,L,R,h))
        m=table[ord(state)-65][3*int(b):][:3]
        if m=='---':return ('halt',t)
        w,d,state=m
        if d=='R':
            h+=1; L=w+L;b=R[:1] or '0';R=R[1:]
        else:
            h-=1; R=w+R;b=L[:1] or '0';L=L[1:]
    return ('open',)
if __name__=='__main__':
    hits={z:find(*z) for z in enum()}
    print(Counter(x[0] for x in hits.values()))
    print(Counter(x for x in hits.values()if x[0]=='ray').most_common(28))
    print(' '.join(s+'-'+v for (s,v),x in hits.items() if x[0]=='open'))
