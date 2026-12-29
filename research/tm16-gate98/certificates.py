"""Reconstruct both Lean proof certificates in a separate build directory.
Generation uses only Python's standard library. The proof readers in Lean
convert the text to proof terms which are checked by the kernel.
"""
from collections import Counter
from pathlib import Path
import hashlib
import sys

here = Path(__file__).resolve().parent

def trace(text, start, size):
    table = text.split('_')
    tape = set()
    state, pos = start, 0
    states, digits = [start], []
    for _ in range(size):
        bit = int(pos in tape)
        act = table[state][3*bit:3*bit+3]
        assert act != '---'
        digits.append(4*bit + 2*int(act[1]=='R') + int(act[0]))
        (tape.add if act[0]=='1' else tape.discard)(pos)
        state = ord(act[2])-65
        states.append(state)
        pos += 1 if act[1]=='R' else -1
    return states, digits

def representatives():
    data = (here/'tables203.txt').read_text().splitlines()
    paths = [trace(row,6,193)[0] for row in data]
    paths += [[s if s<14 else 29-s for s in path] for path in paths]
    ids = {tuple(path):i for i,path in enumerate(paths)}
    assert len(ids)==48
    return ids

labels = representatives()
# No names from the quotient are used in the search, only the read/write/move word.
_,digits = trace((here/'table0.txt').read_text().strip(),0,205)

C=[15, 4, 45, 16, 14, 184, 0, 81, 8, 19, 34, 185, 1, 191]
D={}
A=[]
stat=Counter()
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
    assert (i<16 and j<16 and i!=j) or (16<=i<N and 16<=j<N and W[i]//4==W[j]//4 and W[i]!=W[j])
    return term('F',i,j,t)

class Graph:
    def __init__(self):
        self.rep=list(range(N+1))
        self.why=[term('R',i,i) for i in self.rep]
        self.rows=[[-1,-1] for i in self.rep]
        if N==220: self.rows[N][W[N]//4]=N
        for i in range(16,N):
            self.rows[i][W[i]//4]=i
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
        f=tuple(self.top(i) for i in range(16,N+1))
        assert max(f)<16
        stat["partial"]+=1
        return term('P',0,0,*(self.eq(i,self.top(i)) for i in range(16,N+1)))
    def visit(self):
        stat['calls']+=1
        while True:
            if min(x for i in self.rows[:16] for x in i)>=0:
                stat['full']+=1
                return term('L',0,0,*(self.eq(t,i) for i in range(16) for t in self.rows[i]))
            urgent={x+1 for r in self.rows[:16] for x in r if 0<=x<N}
            urgent=set(map(self.top,urgent))
            best,choice=1000,-1
            forced=False
            for i in range(16,N+1):
                if i!=self.rep[i]:continue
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
        if choice<0:return self.finish()
        children=[]
        for j in range(16):
            g=self.copy()
            no=g.bind(term('H',choice,j))
            if no is None:no=g.visit()
            children.append(term('X',choice,j,no))
        return term('B',choice,0,*children)

def prove():
    g=Graph()
    for j,i in enumerate(C):
        assert g.bind(term('A',16+i,j)) is None
    return g.visit()

def save(t,name):
    ids={};data=[]
    def collect(z):
        if z==-1:return -1
        if z in ids:return ids[z]
        tag,i,j,*deps=A[z]
        ds=[collect(d) for d in deps]
        ids[z]=len(data)
        if tag=="P":
            i=labels[tuple(data[z][2] for z in ds)]
        data.append((tag,i,j,*ds))
        return ids[z]
    collect(t)
    print(name,len(ids),Counter(k[0] for k in data),stat)
    (dest/(name+'.cert')).write_text(''.join(' '.join(map(str,row))+'\n' for row in data))

if __name__=='__main__':
    dest = Path(sys.argv[1])
    for name, depth in [('proof',204), ('family',193)]:
        D.clear()
        A.clear()
        stat.clear()
        W=[-1]*16+digits
        N=16+depth
        save(prove(), name)
        digest=hashlib.sha256((dest/(name+'.cert')).read_bytes()).hexdigest()
        print(name,digest)
