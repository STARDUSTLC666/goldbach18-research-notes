"""Reconstruct the seven Lean proof certificates in a separate build directory.
Generation uses only Python's standard library. The proof readers in Lean
convert the text to proof terms which are checked by the kernel.
"""
from collections import Counter
from pathlib import Path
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

states = 16
def cover(w,k=12):
    from functools import lru_cache
    @lru_cache(None)
    def pick(g,d):
        if not g or d==k:return ()
        m=()
        for r in range(2):
            a=()
            for t in range(4):
                z=tuple(i for i in g if i+d<len(w) and w[i+d]==4*r+t)
                if z:a+=pick(z,d+1) or (z[0],)
            if len(a)>len(m):m=a
        return m
    return list(pick(tuple(i for i in range(len(w)) if w[i]>=0),0))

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
    assert (i<states and j<states and i!=j) or (states<=i<N and states<=j<N and W[i]//4==W[j]//4 and W[i]!=W[j])
    return term('F',i,j,t)

class Graph:
    def __init__(self):
        self.rep=list(range(N+1))
        self.why=[term('R',i,i) for i in self.rep]
        self.rows=[[-1,-1] for i in self.rep]
        for i in range(states,N):
            if W[i]>=0:self.rows[i][W[i]//4]=i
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
        if u<states:return contradiction(u,v,e)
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
            if i<states and j<states:return False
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
        z=term('U',i,j,*[-1 if v==j else self.exclude(i,v) for v in range(states)])
        return self.bind(z)
    def finish(self):
        raise RuntimeError("found a partial solution")
    def visit(self):
        stat['calls']+=1
        while True:
            if states==17 and min(x for i in self.rows[:states] for x in i)>=0:
                stat['full']+=1
                return term('L',0,0,*(self.eq(t,i) for i in range(states) for t in self.rows[i]))
            urgent={x+1 for r in self.rows[:states] for x in r if 0<=x<N}
            urgent=set(map(self.top,urgent))
            best,choice=1000,-1
            forced=False
            for i in range(states,N+1):
                if i!=self.rep[i]:continue
                opts=[j for j in range(states) if self.compatible(i,j)]
                if not opts:
                    return term('B',i,0,*(self.exclude(i,j) for j in range(states)))
                if len(opts)==1:
                    no=self.force(i,opts[0])
                    if no is not None:return no
                    forced=True;continue
                score=4*len(opts)-2*(i in urgent)-(min(self.rows[i])>=0)
                if score<best:best,choice=score,i
            if not forced:break
        if choice<0:return self.finish()
        children=[]
        for j in range(states):
            g=self.copy()
            no=g.bind(term('H',choice,j))
            if no is None:no=g.visit()
            children.append(term('X',choice,j,no))
        return term('B',choice,0,*children)

def prove():
    g=Graph()
    for j,i in enumerate(C):
        assert g.bind(term('A',states+i,j)) is None
    return g.visit()

def save(t,name):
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
    print(name,len(ids),Counter(k[0] for k in data),stat)
    (dest/(name+'.cert')).write_text(''.join(' '.join(map(str,row))+'\n' for row in data))


def pack(xs,bits):
    return sum(v<<(bits*i) for i,v in enumerate(xs))

dest=Path(sys.argv[1])
RANGES=[(117,384),(392,563),(907,1065),(1983,2227),(4115,4485),(7737,8285),(903,1065)]
_,full=trace((here/'table0.txt').read_text().strip(),0,max(y for _,y in RANGES))
samples=['import WindowRules','set_option autoImplicit false','namespace Windows']
for k,(start,end) in enumerate(RANGES):
    states=17 if k==6 else 16
    D.clear(); A.clear(); stat.clear()
    name='cut'+str(k)
    marked=[];digits=[]
    pos=0; seen=set()
    for a in full[start:end]:
        digits.append(a if pos in seen else -1)
        marked.append(a if pos in seen else 8+a%4)
        seen.add(pos)
        pos+=1 if a&2 else -1
    depth=end-start
    C=cover(digits)
    assert len(C)==15
    W=[-1]*states+digits; N=states+depth
    save(prove(),name)
    samples.append(f'def sample{k} : Sample := ⟨{depth}, {pack(marked,4)}, {pack(C,10)}⟩')
(dest/'Samples.lean').write_text('\n'.join(samples+['end Windows','']))
