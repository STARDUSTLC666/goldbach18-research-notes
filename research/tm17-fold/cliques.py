from collections import defaultdict
P=open('label.txt').read().strip().split('_')
def visits(n):
 s=h=0;bits=set()
 for i in range(n):
  j=int(h in bits);d=P[s][3*j:3*j+3]
  yield s,j,d[:2]
  (bits.add if d[0]=='1' else bits.discard)(h)
  h+=1 if d[1]=='R' else -1;s=ord(d[2])-65
def tree(V,ix,depth=0):
 if len(set(V[i][0] for i in ix))==1 or depth>=30:return [ix[0]]
 r=defaultdict(lambda:defaultdict(list))
 for i in ix:
  r[V[i][1]][V[i][2]].append(i)
 def go(u):
  if len(u)==1:return u
  u=[i+1 for i in u if i+1<len(V)]
  return [i-1 for i in tree(V,u,depth+1)]
 return max((sum([go(u) for u in e.values()],[])for e in r.values()),key=len)
