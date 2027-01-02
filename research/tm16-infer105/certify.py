"""Build kernel proof terms for the five independent fragments of row 11. Adapted from R104."""
from pathlib import Path
from collections import Counter
root=Path(__file__).resolve().parent
def parse(table):
    return {(chr(65+i),j):a[3*j:3*j+3] for i,a in enumerate(table.strip().split('_')) for j in (0,1)}
tab=parse((root/'table0.txt').read_text())

def transcript(n):
 h=0;q='A'; t={n-4,n-2}; out=[]
 for i in range(2000000):
  b=int(h in t);a=tab[q,b];out.append((q,b,a,h))
  if a=='---':break
  (t.add if a[0]=='1' else t.discard)(h)
  h+=1 if a[1]=='R' else -1
  q=a[2]
  if h>n+5:break
 assert n==11 and len(out)==1434 and out[-1][2]=="---" and out[-1][1]==0
 return out

def pick(w,g,d=0,lim=10):
 if not g or d==lim:return []
 best=[]
 for b in (0,1):
  a=[]
  for val in (0,1,2,3,4):
   z=[i for i in g if i+d<len(w) and w[i+d]==(b,val)]
   if z:a+=pick(w,z,d+1,lim) or [z[0]]
  if len(a)>len(best):best=a
 return best

import sys
sys.setrecursionlimit(5000)
def term(*args):
    if args not in D:
        D[args]=len(A)
        A.append(args)
    return D[args]
def flip(t):
    x,i,j,*z=A[t]
    if i==j:return t
    if x=='S':return z[0]
    return term('S',j,i,t)
def chain(a,b):
    _,i,j,*_=A[a];_,u,k,*_=A[b]
    assert j==u
    if i==k:return term('R',i,i)
    if i==j:return b
    if j==k:return a
    return term('T',i,k,a,b)
def contradiction(i,j,t):
    assert (i<16 and j<16 and i!=j) or (16<=i<N and 16<=j<N and W[i]//4%2==W[j]//4%2 and W[i]!=W[j])
    return term('F',i,j,t)

# Vertices 0..15 are distinct state names. A later vertex i denotes
# the unknown state at time i-16. Every union carries an equality proof.
class Graph:
    def __init__(self):
        self.rep=list(range(N+1))
        self.why=[term('R',i,i) for i in self.rep]
        self.rows=[[-1,-1] for i in self.rep]
        for i in active:
            if W[i]<8:self.rows[i][W[i]//4]=i
            if W[i]==8:self.rows[i][0]=i

    def copy(self):
        g=object.__new__(Graph)
        g.rep=self.rep.copy();g.why=self.why.copy()
        g.rows=self.rows.copy()
        return g
    def top(self,i):
        u=self.rep[i]
        if self.rep[u]!=u:
            v=self.top(u);self.rep[i]=v
            self.why[i]=chain(self.why[i],self.why[u])
        return self.rep[i]
    def eq(self,i,j):
        assert self.top(i)==self.top(j)
        return chain(self.why[i],flip(self.why[j]))
    def bind(self,proof):
        _,i,j,*_=A[proof]
        u=self.top(i);v=self.top(j)
        if u==v:return
        e=chain(flip(self.why[i]),chain(proof,self.why[j]))
        if u< v:u,v,e=v,u,flip(e)
        if u<16:return contradiction(u,v,e)
        self.rep[u]=v;self.why[u]=e
        both=[];row=self.rows[v].copy()
        for b,h in enumerate(self.rows[u]):
            if h<0:continue
            if row[b]<0 or row[b]==N:row[b]=h
            elif h!=N:both.append((h,row[b]))
        self.rows[v]=row
        for i,j in both:
            p=self.eq(i,j)
            if W[i]!=W[j]:return contradiction(i,j,p)
            no=self.bind(term('N',i+1,j+1,p))
            if no is not None:return no
    def compatible(self,i,j):
        def trial(i,j,seen):
            i,j=self.top(i),self.top(j)
            if i==j:return True
            if i<16 and j<16:return False
            if (i,j) in seen:return True
            seen.add((i,j))
            for x,y in zip(self.rows[i],self.rows[j]):
                if 0<=x<N and 0<=y<N and (W[x]!=W[y] or not trial(x+1,y+1,seen)):return False
            return True
        return trial(i,j,set())
    def exclude(self,i,j):
        h=term('H',i,j)
        no=self.copy().bind(h)
        assert no is not None
        return term('X',i,j,no)
    def force(self,i,j):
        z=term('U',i,j,*[-1 if v==j else self.exclude(i,v) for v in range(16)])
        return self.bind(z)
    def finish(self):
        return solution(self)
    def visit(self):
        stat['calls']+=1

        while True:
            if all(r>=0 and (W[r]==8 or self.top(r+1)<16) for row in self.rows[:16] for r in row):
                return self.finish()
            urgent={x+1 for r in self.rows[:16] for x in r if 0<=x<N and W[x]!=8}
            urgent=set(map(self.top,urgent))
            best,choice=1000,-1
            forced=False
            for i in active:
                if i!=self.rep[i] or (i not in urgent and self.rows[i]==[-1,-1]):continue
                opts=[j for j in range(16) if self.compatible(i,j)]
                if not opts:
                    return term('B',i,0,*(self.exclude(i,j) for j in range(16)))
                if len(opts)==1:
                    no=self.force(i,opts[0])
                    if no is not None:return no
                    forced=True;continue
                score=4*len(opts)-2*(i in urgent)-(min(self.rows[i])>=0)
                if score<best:best,choice=score,i
            if not forced:break
        if choice<0:raise RuntimeError("partial table")
        children=[]
        for j in range(16):
            g=self.copy()
            no=g.bind(term('H',choice,j))
            if no is None:no=g.visit()
            children.append(term('X',choice,j,no))
        return term('B',choice,0,*children)

# Canonical labels are obtained from the zero slots in this leaf.
# Both directions of the permutation are checked by InferRules.lean.
def solution(g):
    names=''.join(O[r-16][0] for r,b in g.rows[:16])
    assert sorted(names)==list('ABCDEFGHIJKLMNOP')
    perm=sum(names.index(chr(65+i))<<(4*i) for i in range(16))
    inv=sum((ord(q)-65)<<(4*i) for i,q in enumerate(names))
    def target(j):
        return ord(names[g.top(g.rows[names.index(chr(65+j))][0]+1)])-65
    x,y=target(3),target(12)
    assert x in (0,2,13) and y in (0,2,13)
    stat['leaf']+=1
    hits.add((x,y))
    links=[]
    for j in range(32):
        k=names.index(chr(65+j//2))
        r=g.rows[k][j%2]
        links.append(g.eq(r,k))
        if W[r]!=8:links.append(g.eq(r+1,g.top(r+1)))
    return term('L',perm+inv*2**64,x+16*y,*links)

def save(t):
    ids={};data=[]
    def collect(z):
        if z==-1:return -1
        if z in ids:return ids[z]
        tag,i,j,*deps=A[z]
        ds=[collect(d) for d in deps]
        ids[z]=len(data)
        data.append((tag,i,j,*ds))
        return ids[z]
    collect(t)
    print('generated nodes',len(ids),Counter(k[0] for k in data),stat)
    (dest/'infer.cert').write_bytes((''.join(' '.join(map(str,row))+'\n' for row in data)).encode())
def gen():
    packed=sum(d<<(4*i) for i,d in enumerate(W[16:]))
    anchors=sum(t<<(11*i) for i,t in enumerate(C))
    full=sum((4*b+int(a[0])+2*int(a[1]=='R'))<<(4*i) for i,(q,b,a,h) in enumerate(O[:-1]))
    ref=sum((64 if a=='---' else 32*int(a[0])+16*int(a[1]=='R')+ord(a[2])-65)<<(7*i) for i,a in enumerate(tab.values()))
    out=f"""import InferRules
set_option autoImplicit false
namespace Infer105
def sample : Sample := ⟨{len(O)},{packed},{anchors}⟩
def actions : ℕ := {full}
theorem matchesTable : word = {ref} := rfl
end Infer105
"""
    (dest/'Sample11.lean').write_bytes(out.encode())

dest=Path(sys.argv[1])
dest.mkdir(parents=True,exist_ok=True)
hits=set()
def go(n=11):
 global O,W,N,stat,A,D,C,active
 O=transcript(n)
 w=[(b,4 if a=='---' else int(a[0])+2*int(a[1]=='R'))for q,b,a,h in O]
 W=[-1]*16+[4*b+val if val!=4 else 8 for b,val in w]
 keep=[(0,72),(350,398),(880,896),(1207,1234),(1376,1434)]
 for i in range(len(O)):
  if not any(l<=i<r for l,r in keep):w[i]=(3,3);W[16+i]=9
 C=pick(w,range(len(O)))
 print(n,len(W),C,flush=True)
 N=len(W);active=[i for i in range(16,N) if W[i]!=9 or W[i-1]<8]
 D={};A=[];stat=Counter()
 g=Graph()
 for j,i in enumerate(C):
  assert g.bind(term('A',16+i,j)) is None
 gen()
 t=g.visit()
 save(t)
 print("solutions",sorted(hits))
if __name__=='__main__':go()
