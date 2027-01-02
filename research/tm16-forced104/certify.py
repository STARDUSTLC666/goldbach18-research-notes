"""Rebuild the motion words and eleven finite proof certificates."""
from collections import Counter
from pathlib import Path
import sys
root=Path(__file__).resolve().parent
dest=Path(sys.argv[1])
cases=[(0,300,43),(320,780,432),(880,1690,1086),(1810,2800,2588)]
def trace(k):
    table=(root/'table0.txt').read_text().strip().split('_')
    h=q=0
    tape=set()
    out=[]
    for _ in range(k):
        b=int(h in tape)
        w,d,s=table[q][b*3:b*3+3]
        out.append((h,4*b+int(w)+2*int(d=='R')))
        (tape.add if w=='1' else tape.discard)(h)
        h+=1 if d=='R' else -1
        q=ord(s)-65
    return out

def cover(w,k=12):
    def pick(g,d):
        if not g or d==k:return ()
        best=()
        for b in (0,1):
            a=()
            for out in range(4):
                z=tuple(i for i in g if i+d<len(w) and w[i+d]==4*b+out)
                if z:a+=pick(z,d+1) or (z[0],)
            if len(a)>len(best):best=a
        return best
    return list(pick(tuple(i for i in range(len(w)) if w[i]<8),0))[:14]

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
        for i in range(16,N):
            if W[i]<8:self.rows[i][W[i]//4]=i
        # The last slot in the short tests must be enabled. Its output is free.
        if len(W)>N:self.rows[N][W[N]//4]=N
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
        raise RuntimeError("found a partial solution")
    def visit(self):
        stat['calls']+=1
        if stat['calls']%5000==0:print(len(A),stat,flush=True)
        while True:
            if min(x for i in self.rows[:16] for x in i)>=0:
                stat['full']+=1
                return term('L',0,0,*(self.eq(t,i) for i in range(16) for t in self.rows[i]))
            urgent={x+1 for r in self.rows[:16] for x in r if 0<=x<N}
            urgent=set(map(self.top,urgent))
            best,choice=1000,-1
            forced=False
            for i in range(16,N+1):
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
        data.append((tag,i,j,*ds))
        return ids[z]
    collect(t)
    print(name,len(ids),Counter(k[0] for k in data),stat)
    (dest/(name+'.cert')).write_text(''.join(' '.join(map(str,row))+'\n' for row in data))



R=trace(max(b for a,b,k in cases))
out='import MotionRules\nset_option autoImplicit false\nnamespace Cut104\n'
for z,(a,b,k) in enumerate(cases):
    for selected in (0,1):
        seen=set()
        digits=[]
        for j in range(a,b):
            x,v=R[j]
            if j==k:
                assert x not in seen
                v=v%4+4*selected
            elif x not in seen:
                v+=8
            seen.add(x)
            digits.append(v)
        C=cover(digits)
        assert len(C)==14
        D={};A=[];stat=Counter()
        W=[-1]*16+digits
        N=16+len(digits)
        label='t'+str(z)+str(selected)
        packed=sum(d<<(4*i) for i,d in enumerate(digits))
        anchors=sum(t<<(10*i) for i,t in enumerate(C))
        out+=f'def {label} : Sample := ⟨{b-a},{packed},{anchors}⟩\n'
        print(label,a,b,k,R[k][0]-R[a][0],C,flush=True)
        save(prove(),label)
(dest/'Observations.lean').write_text(out+'end Cut104\n')

# Three branches for a defined read after move 200.
R=trace(201)
out='import MotionRules\nset_option autoImplicit false\nnamespace Cut104\n'
todo=[]
for label,bits in [('firstA',{43:1}),('firstB',{43:0,17:0}),('firstC',{43:0,17:1})]:
    seen=set();digits=[]
    for j,(x,v) in enumerate(R):
        if j in bits:
            assert x not in seen
            v=v%4+4*bits[j]
        elif x not in seen:v+=8
        seen.add(x);digits.append(v)
    assert digits[200]//4==0
    C=cover(digits[:200])
    assert len(C)==14
    packed=sum(d<<(4*i) for i,d in enumerate(digits))
    anchors=sum(t<<(10*i) for i,t in enumerate(C))
    out+=f'def {label} : Sample := ⟨200,{packed},{anchors}⟩\n'
    print(label,C,flush=True)
    todo.append((label,C,digits))
(dest/'SmallSamples.lean').write_text(out+'end Cut104\n')
for label,C,digits in todo:
    D={};A=[];stat=Counter()
    W=[-1]*16+digits
    N=216
    save(prove(),label)
