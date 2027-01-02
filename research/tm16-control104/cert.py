from data import *
from itertools import combinations
from collections import defaultdict, deque
from dataclasses import dataclass
import sys
class Done(Exception):pass

class EqGraph:
    def __init__(self,n,kind):
        self.kind=kind
        self.v=list(range(n))
        self.z=[0]*n
        self.g=defaultdict(list)
    def rel(self,i,j):
        if self.v[i]==self.v[j]:return self.z[i]^self.z[j]
    def term(self,i,j):
        if i==j:return ('refl' if self.kind=='s' else 'br',i)
        queue=deque([i])
        seen={i:(None,None)}
        while queue:
            u=queue.popleft()
            for v,t in self.g[u]:
                if v in seen:continue
                seen[v]=(u,t)
                if v==j:break
                queue.append(v)
            if j in seen:break
        u,t=seen[j]
        while u!=i:
            v,r=seen[u]
            t=('chain',v,u,j,r,t) if self.kind=='s' else ('bc',v,u,j,bool(self.rel(v,u)),bool(self.rel(u,j)),r,t)
            u=v
        return t
    def bind(self,i,j,z,t):
        u,v=self.v[i],self.v[j]
        if u==v:
            if self.rel(i,j)!=z:
                assert self.kind=='b'
                raise Done(('impossible',i,j,*([self.term(i,j),t] if z else [t,self.term(i,j)])))
            return False
        d=self.z[i]^self.z[j]^z
        self.g[i].append((j,t))
        self.g[j].append((i, ('rev',i,j,t) if self.kind=='s' else ('bv',i,j,bool(z),t)))
        for a,x in enumerate(self.v):
            if x==v:self.v[a]=u;self.z[a]^=d
        return True

def dname(i,j):return 'd'+str(i)+'_'+str(j)
def prove(a,b,known):
    s=EqGraph(16,'s');w=EqGraph(2*K,'b')
    s.bind(a,b,0,'hyp')
    def ne(i,j):
        if (min(i,j),max(i,j)) in known:
            return dname(i,j) if i<j else ('rvNot',j,i,dname(j,i))
    while True:
        for i,j in known:
            if s.rel(i,j)==0:raise Done(('clash',i,j,dname(i,j),s.term(i,j)))
        changed=False
        groups=defaultdict(list)
        for i in range(K):groups[s.v[S[i]]].append(i)
        for g in groups.values():
            for i,j in combinations(g,2):
                z=ne(S[i+1],S[j+1])
                if dirn[i]!=dirn[j] or z or w.rel(i,j)==1:
                    if w.rel(R[i],R[j])==1:continue
                    h=s.term(S[i],S[j])
                    if dirn[i]!=dirn[j]:t=('dir',i,j,'rfl','rfl',h)
                    elif z:t=('separate',i,j,'rfl',h,z)
                    else:t=('output',i,j,'rfl',h,w.term(i,j))
                    changed|=w.bind(R[i],R[j],1,t)
                elif w.rel(R[i],R[j])==0:
                    if w.rel(i,j)==0 and s.rel(S[i+1],S[j+1])==0:continue
                    h=(i,j,'rfl',s.term(S[i],S[j]),w.term(R[i],R[j]))
                    changed|=w.bind(i,j,0,('copied',*h))
                    changed|=s.bind(S[i+1],S[j+1],0,('follow',*h))
        if not changed:return
class Output:
    def __init__(self):
        self.out=[]
        self.terms={}
    def write(self,t):
        if type(t) in [int,bool]:return str(t).lower()
        if isinstance(t,str):return '('+t+' c)' if t.startswith('d') else t
        if t in self.terms:return self.terms[t]
        v=t[0]+' c '+' '.join(self.write(x) for x in t[1:])
        tag='x'+str(len(self.terms))
        self.terms[t]=tag
        self.out.append('  have '+tag+' := '+v)
        return tag
    def emit(self,t):
        tag=self.write(t)
        return '\n'.join(self.out+['  exact '+tag,''])
def cert():
    known=[]
    results={}
    while True:
        before=len(known)
        for a,b in combinations(range(16),2):
            if (a,b) in known:continue
            try:prove(a,b,known)
            except Done as e:
                results[a,b]=e.args[0]
                known.append((a,b))
        if len(known)==before:break
    assert len(known)==120, (len(known),known)
    lines=['import MapRules','set_option autoImplicit false','set_option maxHeartbeats 4200000','namespace QuickMap','variable (c : Case)']
    for i,j in known:
        lines+=['theorem '+dname(i,j)+' : ¬eq c '+str(i)+' '+str(j)+' := by','  intro hyp',Output().emit(results[i,j])]
    lines+=['end QuickMap']
    return '\n'.join(lines)+'\n'
if __name__=='__main__':
    Path('MapProof.lean').write_text(cert())
