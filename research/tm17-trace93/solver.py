"""Decision tree generator for the finite 17-colour trace problem."""
from collections import Counter
from pathlib import Path

W=list(map(int,Path('word').read_text()[:207]))
N=17+len(W)
W=[-1]*17+W
C=[43,4,33,89,204,17,146,188,193,19,160,73,77,148,23]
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
    assert (i<17 and j<17 and i!=j) or (17<=i<N and 17<=j<N and W[i]//4==W[j]//4 and W[i]!=W[j])
    return term('F',i,j,t)

class Graph:
    def __init__(self):
        self.rep=list(range(N+1))
        self.why=[term('R',i,i) for i in self.rep]
        self.rows=[[-1,-1] for i in self.rep]
        for i in range(17,N):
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
        if u<17:return contradiction(u,v,e)
        self.rep[u]=v;self.why[u]=e
        both=[];row=self.rows[v].copy()
        for b,h in enumerate(self.rows[u]):
            if h<0:continue
            if row[b]<0:row[b]=h
            else:both.append((h,row[b]))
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
            if i<17 and j<17:return False
            if (i,j) in seen:return True
            seen.add((i,j))
            for x,y in zip(self.rows[i],self.rows[j]):
                if x>=0 and y>=0 and (W[x]!=W[y] or not trial(x+1,y+1,seen)):return False
            return True
        return trial(i,j,set())
    def exclude(self,i,j):
        h=term('H',i,j)
        no=self.copy().bind(h)
        assert no is not None
        return term('X',i,j,no)
    def force(self,i,j):
        z=term('U',i,j,*[-1 if v==j else self.exclude(i,v) for v in range(17)])
        return self.bind(z)
    def finish(self):
        f=tuple(self.top(i) for i in range(17,N+1))
        assert max(f)<17
        stat["partial"]+=1
        return term('P',0,0,*(self.eq(i,self.top(i)) for i in range(17,N+1)))
    def visit(self):
        stat['calls']+=1
        while True:
            if min(x for i in self.rows[:17] for x in i)>=0:
                stat['full']+=1
                return term('L',0,0,*(self.eq(t,i) for i in range(17) for t in self.rows[i]))
            urgent={x+1 for r in self.rows[:17] for x in r if x>=0}
            urgent=set(map(self.top,urgent))
            best,choice=1000,-1
            forced=False
            for i in range(17,N+1):
                if i!=self.rep[i]:continue
                opts=[j for j in range(17) if self.compatible(i,j)]
                if not opts:
                    return term('B',i,0,*(self.exclude(i,j) for j in range(17)))
                if len(opts)==1:
                    no=self.force(i,opts[0])
                    if no is not None:return no
                    forced=True;continue
                score=4*len(opts)-2*(i in urgent)-(min(self.rows[i])>=0)
                if score<best:best,choice=score,i
            if not forced:break
        if choice<0:return self.finish()
        children=[]
        for j in range(17):
            g=self.copy()
            no=g.bind(term('H',choice,j))
            if no is None:no=g.visit()
            children.append(term('X',choice,j,no))
        return term('B',choice,0,*children)

def prove(k):
    g=Graph()
    for j,i in enumerate(C+[k]):
        assert g.bind(term('A',17+i,j)) is None
    for i in ([16,52] if k==56 else [16] if k==52 else []):
        no=g.bind(term('I',17+i,17+89))
        if no is not None:return no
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
    Path(name+'.cert').write_text(''.join(' '.join(map(str,row))+'\n' for row in data))
if __name__=='__main__':
    for k in (56,52,16):
        stat.clear()
        save(prove(k),'m'+str(k))
        print(len(A))
