"""Independent checks in absolute coordinates. Finite tests do not replace Lean."""
from itertools import product
from pathlib import Path
import re

base=Path(__file__).parent
roles='IABDFGHKLMN'
states='ABFGHIKLMNC'
color=(0,0,0,1,1,0)

def readtable():
    s=(base/'table.txt').read_text().strip().split('_')
    assert len(s)==11
    out={}
    for i,row in enumerate(s):
        assert len(row)==6
        for b in (0,1):
            act=row[3*b:3*b+3]
            if act!='---':
                out[roles[i],b]=int(act[0]),(1 if act[1]=='R' else -1),roles[ord(act[2])-65]
    text=(base/'src/PortExact.lean').read_text().split('def rows')[1].split('def verify')[0]
    code=re.findall(r'none|some \((?:true|false),(?:true|false),[0-9]+\)',text)
    assert len(code)==22
    for k,t in enumerate(code):
        item=out.get((roles[k//2],k%2))
        if t=='none':
            assert item is None
        else:
            w,d,n=t[6:-1].split(',')
            assert item==(int(w=='true'),1 if d=='true' else -1,roles[int(n)])
    return out

def bare(c):
    x,z,w,r,v,u=c
    return {
        ('A',r):(x,1,'A'), ('A',1-r):(z,1,'K'),
        ('B',u):(1-w,1,'B'), ('B',1-u):(1-u,-1,'C'),
        ('F',v):(1-w,1,'F'), ('F',1-v):(u,-1,'M'),
        ('G',w):(1-r,-1,'H'), ('G',1-w):(v,-1,'G'),
        ('H',z):(r,-1,'I'), ('H',1-z):(r,-1,'H'),
        ('I',x):(z,1,'L'), ('I',1-x):(1-x,1,'A'),
        ('K',v):(w,1,'N'), ('L',r):(1-z,1,'L'),
        ('L',1-r):(w,1,'F'), ('M',1-w):(1-v,-1,'G'),
        ('N',v):(1-w,1,'N'), ('N',1-v):(1-w,1,'B'),
        ('C',1-w):(1-v,-1,'G')
    }

def conflicts(p):
    # Distinguish roles at any finite depth in the partial transition graph.
    bad=set()
    while True:
        more=set()
        for a,b,v in product(states,states,range(2)):
            x,y=p.get((a,v)),p.get((b,v))
            if x and y and (x[:2]!=y[:2] or (x[2],y[2]) in bad):
                more.add((a,b))
        if more<=bad:return bad
        bad|=more

def simulate(c,p,n,limit):
    x,z,w,r,v,u=c
    bits=[1-x,z,w]+[1-w]*(n-1)+[1-u]
    tape={i+1-len(bits) for i,b in enumerate(bits) if b}
    pos=0
    q='B'
    for t in range(limit+1):
        b=int(pos in tape)
        a=p.get((q,b))
        if a is None or t==limit or (q=="B" and pos>3 and c==color and not b):return t,q,b,pos,tape
        w,d,q=a
        (tape.add if w else tape.discard)(pos)
        pos+=d
    raise AssertionError

def aliases():
    for c in product(range(2),repeat=6):
        p=bare(c)
        assert len(p)==19
        bad=conflicts(p)
        assert all((a,b) in bad for a,b in product(states[:-1],repeat=2)
                   if a!=b and {a,b}!={'M','K'})
        assert (('M','K') in bad)==(c[2]!=c[4])
        assert simulate(c,p,2,40)[:3]==(7,'K',1-c[4])
        assert simulate(c,p,3,40)[:3]==(18,'M',c[2])
    print('64 encodings, 19 equations, aliases and both local clocks verified')

def compare():
    m=readtable()
    fold=lambda s: 'M' if s=='C' else s
    for (q,b),(a,d,j) in bare(color).items():
        assert m[fold(q),b]==(a,d,fold(j))
    assert len(m)==21 and ('D',0) not in m
    for early in (True,False):
        v={k:r for k,r in m.items() if k[0]!='D' and k!=('K',0) and k!=('M',0)}
        if early:v['M',0]=(0,1,'B')
        else:v['K',0]=(0,1,'M')
        probes=[simulate(color,v,n,40)[0] for n in (2,3,4)]
        assert probes==([7,29,30] if early else [15,18,31])
        print('10-state control on inputs 2, 3, 4. Stops after',probes)
    for n in range(2,64):
        d=max(j for j in range(1,n) if not n%j)
        t,q,b,h,tape=simulate(color,m,n,600000)
        if d>1:
            assert (q,b,h)==('D',0,1-d) and t<600000
            assert tape=={0,-n-2}
        else:
            assert t<600000 and q=="B" and h==4
    print('11-state upper bound, table and trials 2 through 63 checked')
if __name__=='__main__':
    aliases()
    compare()
