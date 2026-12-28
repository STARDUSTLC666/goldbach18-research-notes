"""Explain forced equalities between hidden controller states from the fixed action log.
An equality forest records predecessor justifications. A breadth-first search
supplies each discriminating sequence under the equalities already proved."""
from collections import deque,defaultdict
from itertools import combinations
from cliques import tree
from emit import N,V
anchors=sorted(tree(V[:N], [i for i in range(N) if V[i][1]==1]),key=lambda i:V[i][0])
assert len(anchors)==17
root=list(range(N+1));sets=[[i] for i in root]
adj=[[] for i in root]
expr=[]
def find(i):
 while i!=root[i]:i=root[i]
 return i
def path(i,j):
 if i==j:return ()
 assert find(i)==find(j)
 todo=[(i,())]
 visited={i}
 for p,pr in todo:
  for q,k in adj[p]:
   if q in visited:continue
   if q==j:return pr+(k,)
   todo.append((q,pr+(k,)));visited.add(q)
 raise ValueError(i,j)
def join(i,j,rule):
 a,b=find(i),find(j)
 if a==b:return
 assert V[i][0]==V[j][0]
 if len(sets[b])>len(sets[a]):a,b=b,a
 root[b]=a;sets[a]+=sets[b];sets[b]=[]
 expr.append((i,j,rule));k=len(expr)
 adj[i].append((j,k));adj[j].append((i,-k))
def why(i,j):
 for u in range(6):
  a=i+u;b=j+u
  if max(a,b)>=N or V[a][1]!=V[b][1]:break
  if V[a][2]!=V[b][2]:return 'direct'
 todo=[(i,j,())]
 seen=set()
 for x,y,e in todo:
  a,b=find(x),find(y)
  if (a,b) in seen or a==b:continue
  seen.add((a,b))
  for bit in range(2):
   if (a,bit) not in src or (b,bit)not in src:continue
   p=x if x<N and V[x][1]==bit else src[a,bit]
   q=y if y<N and V[y][1]==bit else src[b,bit]
   seq=e+((p,q),)
   if V[p][2]!=V[q][2]:
    left,right=i,j;res=[]
    for r,s in seq:
     res.append((r,s,path(left,r),path(right,s)))
     left,right=r+1,s+1
    return res
   todo.append((p+1,q+1,seq))
def derive():
 global src
 while True:
  size=len(expr);src={}
  for g in list(sets):
   if not g:continue
   for bit in (0,1):
    a=[i for i in g if i<N and V[i][1]==bit]
    if not a:continue
    p=a[0];src[find(p),bit]=p
    for j in a[1:]:
     if find(p+1)!=find(j+1):join(p+1,j+1,('step',path(p,j)))
  if size!=len(expr):continue
  merges=[]
  for g in sets:
   if not g:continue
   i=g[0];j=anchors[V[i][0]]
   if find(i)==find(j):continue
   reasons=[]
   for a in anchors:
    if a==j:reasons.append(None);continue
    e=why(i,a)
    if not e:break
    reasons.append(e)
   if len(reasons)==17:merges.append((i,j,('force',reasons)))
  if not merges:break
  for a,b,rule in merges:join(a,b,rule)
 assert len(sets)-len(expr)==17
goals={}
def needed(p):
 for k in p:
  k=abs(k)
  if k in goals:continue
  x,y,(op,why)=expr[k-1]
  goals[k]=op
  if op=='step':needed(why)
  else:
   for witness in why:
    if not witness or witness=='direct':continue
    for i,j,a,b in witness:needed(a);needed(b)
def labelPath(i):return path(i,anchors[V[i][0]])
def targets():
 needed(labelPath(0))
 out=[]
 for j in range(17):
  for bit in range(2):
   visits=[i for i in range(N)if V[i][:2]==(j,bit)]
   def score(i):
    p=labelPath(i)+labelPath(i+1)
    return (sum(abs(k) not in goals for k in p),len(p),i)
   t=min(visits,key=score);out.append(t)
   for u in [t,t+1]:needed(labelPath(u))
 return out
if __name__=='__main__':
 derive();out=targets()
 from collections import Counter
 print(anchors,out,len(expr),len(goals),Counter(goals.values()))
 print(Counter('simple' if all(z==None or z=='direct'for z in expr[k-1][2][1])else 'hard' for k in goals if goals[k]=='force'))
 print(sum(len(z)for k in goals if goals[k]=='force'for z in expr[k-1][2][1] if z and z!='direct'))

