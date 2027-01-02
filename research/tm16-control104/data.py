from tran import *
from pathlib import Path
K=186
ev=list(sim(K))
S=[r[1] for r in ev]+[ev[-1][5]]
dirn=[r[4] for r in ev]
rd=[r[2] for r in ev]
pos=[r[6]+24 for r in ev]+[ev[-1][6]+2*ev[-1][4]-1+24]
W=[r[3] for r in ev]
last={}
R=[]
for i in range(K):R.append(last.get(pos[i],K+i));last[pos[i]]=i
def packed(name,d,w):
 assert all(0<=x<2**w for x in d)
 n=sum(x<<(w*i)for i,x in enumerate(d))
 return f'def {name} (i : ℕ) := ({n} >>> ({w}*i))%{2**w}\n'
