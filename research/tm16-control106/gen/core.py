"""Build proof witnesses from Pair16. The checker trusts no Python search result."""
import sys
from collections import Counter, defaultdict, deque
from pathlib import Path
from itertools import product
if hasattr(sys,"set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)
dest=Path(sys.argv[1])
S="ABCDEFGHIJKLMNOP"
def tab():
    rows=(Path(__file__).resolve().parents[1]/'table0.txt').read_text().strip().split('_')
    return {(s,b):row[3*b:3*b+3] for s,row in zip(S,rows) for b in (0,1)}

def observations(t,n,start='A',cap=1000000,blank=False):
 p=0;s=start;seen={};tape={n-4,n-2} if not blank else set()
 for i in range(cap):
  b=int(p in tape)
  a=t[s,b]
  yield (s,b,a,i,p,seen.get(p))
  if a=='---':return
  seen[p]=(s,b)
  (tape.add if a[0]=='1'else tape.discard)(p)
  p+=1 if a[1]=='R'else -1;s=a[2]
  if p>n+12 and not blank:return

obs=list(observations(tab(),11))
slots=[(ord(s)-65)*2+b for s,b,*_ in obs]
assert len(obs)==1434 and set(slots)==set(range(32)) and slots[-1]==26
allmask=(1<<32)-1-(1<<26)
ref=sum((a[1]=='R')<<i for i,a in enumerate(tab().values()))
wild=sum(1<<j for j in [6,7,9,27])
def returns(width):
 choices={}
 def gen(i,j,h,m,v):
  if j>=len(slots)-1 or j-i>=width:return
  s=1<<slots[j]
  for b in (0,1):
   if s&m and (b!=bool(s&v)):continue
   w=h+2*b-1
   mm=m|s;vv=v|s*b
   if w!=0:gen(i,j+1,w,mm,vv); continue
   key=mm,vv,slots[i],slots[j+1]
   if key not in choices:choices[key]=(i,j+1)
 for i in range(len(slots)-2):gen(i,i,0,0,0)
 return [(a,b,r+16,x//2,x%2,i,j)for (a,b,r,x),(i,j) in choices.items()]

bulk=allmask^wild
def trip(m,v):
 prev={}
 out=[]
 h=0
 for j,b in enumerate(slots):
  if h in prev:
   i=prev[h]
   out.append((slots[i]+16,b//2,b%2,i,j))
  if not ((m>>b)&1):
   prev={};h=0;continue
  prev[h]=j;h+=2*((v>>b)&1)-1
 return sorted(out,key=lambda t:(t[-1]-t[-2],t[-1]))
def failure(edges):
 g=[[]for _ in range(48)];roots=list(range(48));eq=[0]*48
 for a,b,f,i,j in edges:
  x,y,r=a,b,f
  while roots[x]!=x:r^=eq[x];x=roots[x]
  while roots[y]!=y:r^=eq[y];y=roots[y]
  if x!=y:
   roots[y]=x;eq[y]=r
   g[a].append((b,i,j));g[b].append((a,i,j));continue
  if r:
   L=deque([(a,[])])
   while L:
    x,t=L.popleft()
    if x==b:return a,t+[(i,j)]
    for y,k,l in g[x]:
     if (k,l) not in t:L.append((y,t+[(k,l)]))
   raise ValueError
def make(width=6,cut=18):
 ps=returns(width)
 groups=Counter(j for mask,_,*r in ps for j in range(32)if mask>>j&1)
 order=[s for s,_ in groups.most_common()]
 top=Counter();hits=Counter();used=set();counts=Counter();ans=[]
 def rec(m,v,c):
  top['nodes']+=1
  if m&bulk==bulk and (v&bulk in (0,bulk)):
   top['stream']+=1;return ('S',m,v)
  if m==allmask and v in (ref,allmask^ref):
   top['real']+=1;return ('R',m,v)
  edges=[t[2:]for t in c if not (t[0]&~m)]
  edges.sort(key=lambda x:x[-1]-x[-2])
  err=failure(edges)
  if err==None and m.bit_count()>=cut:err=failure(trip(m,v))
  if err!=None:
   counts[len(err[1])]+=1
   for i,j in err[1]:hits[j-i]+=1;used.add((i,j))
   return ('X',m,v,err)
  if m==allmask:raise ValueError(hex(v))
  z=next(j for j in order if not m>>j&1)
  g=1<<z
  return ('B',m,v,z,rec(m|g,v,[t for t in c if not t[1]&g]),rec(m|g,v|g,[t for t in c if not(t[0]^t[1])&g]))
 tree=rec(0,0,ps)
 print(width,cut,top,len(used),sum(hits.values()),max(hits),counts,hits.most_common(10),flush=True)
 return tree

def candidate(D):
 h=0; last={};wanted=defaultdict(lambda:[0,0]);z={}
 for j,x in enumerate(slots):
  if h not in last:wanted[x//2][x%2]+=1
  last[h]=j
  h+=2*((D>>x)&1)-1
 bits=[int(wanted[s][1]>wanted[s][0]) for s in range(16)]
 w=[None]*32;h=0;last={}
 for i,x in enumerate(slots):
  b=bits[x//2]^x%2
  if h in last:
   old=last[h]
   if w[old] not in (None,b):return None
   w[old]=b
  else:z[h]=b
  last[h]=x
  h+=2*((D>>x)&1)-1
 w=[a or 0 for a in w]
 return sum(v<<i for i,v in enumerate(bits)),sum(v<<i for i,v in enumerate(w)),[a for a,b in z.items() if b]
