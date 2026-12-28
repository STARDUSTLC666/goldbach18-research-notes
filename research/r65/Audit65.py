"""Absolute-coordinate audit of the R65 search. Infinite orbits are proved in Lean."""
from collections import Counter
from pathlib import Path
from itertools import combinations
import re
import sys

here = Path(__file__).resolve().parent
old = here/'R64' if (here/'R64').exists() else here.parent/'r64'
sys.path.insert(0,str(old))
from Audit64 import action, template, run, check, early, drift, bounds

root = here/'new'
counts = Counter()


def machine(title, cube):
    A = template(title)
    for i,v in zip([12,20,22,24,34],cube):
        A[i] = action(v)
    return A


def decode(t):
    return tuple(None if x=='none' else int(x.split()[1]) for x in t.split(','))


def match(x, y):
    return all(u is None or u==v for u,v in zip(x,y))


def traces(title):
    res = []
    for src in sorted(root.glob(title+'Set*x65.lean')):
        t = src.read_text()
        r = re.findall(r'\(⟨([^⟩]+)⟩,\.(early|stop|drift) ([^)\n]+(?:\))?)',t)
        assert len(r)==t.count('⟩,.')
        for a,kind,tail in r:
            cube = decode(a)
            assert len(cube)==5 and cube[4] is not None
            A = machine(title,cube)
            args = list(map(int,re.findall(r'-?\d+',tail)))
            if kind=='early':
                early(A,*args)
            elif kind=='stop':
                check(A,kind,args)
            else:
                p,q,n,k,j = args
                assert ('true' in tail) != ('false' in tail)
                drift(A,*run(A,p,q,n)[:2],'true' in tail,k,j)
            counts[kind] += 1
            res.append(cube)
    return res


def growth(title):
    src = (root/('Grow'+title+'64.lean')).read_text()
    out = []
    for a,p,q,t,i,z in re.findall(r'⟨⟨([^⟩]+)⟩,(\d+),(\d+),(\d+),(\d+),\[([^\]]*)\]⟩',src):
        p,q,t,i = map(int,(p,q,t,i))
        assert bounds(p,q)[1] is not None
        cube = decode(a)
        A = machine(title,cube)
        tail = ''.join('1' if v=='true' else '0' for v in z.split(',') if v)
        for j in range(7):
            state,T,_ = run(A,p,q,t+2*j*j+(4*i+20)*j)
            pattern = '010'+'1'*(2*(i+j)+3)+'0'+tail
            assert state=='O' and T=={k for k,c in enumerate(pattern) if c=='1'}
        out.append(cube)
    assert len(out)==src.count('⟨⟨')
    return out


def alternating():
    cube = (None,49,23,48,51)
    A = machine('Mid',cube)
    for n in range(31):
        P = '01'*(n+1)+'11100111'
        s,T,_ = run(A,3,2,3*n*n+7*n+12)
        assert s=='K' and T=={j for j,t in enumerate(P) if t=='1'}
    return cube


def audit(title):
    text = (root/(title+'Rows65.lean')).read_text()
    rows = [(tuple(map(int,k.split(','))),int(m)) for k,m in
            re.findall(r'\(\((\d+,\d+,\d+,\d+)\),(\d+)\)',text)]
    assert [k for k,m in rows] == sorted(set(k for k,m in rows))
    R = dict(rows)
    assert len(R) == (619 if title=='Fast' else 660)
    # No tree lookup here. Accumulate every applicable certificate by projection.
    index = {}
    D = traces(title)
    for x in D:
        index[x[:4]] = index.get(x[:4],0) | (1<<x[4])
    left = set()
    for row,u in rows:
        m = 2**73-1
        for bits in range(16):
            key = tuple(t if bits>>j&1 else None for j,t in enumerate(row))
            m &= ~index.get(key,0)
        assert m==u
        left.update(row+(i,) for i in range(73) if m>>i&1)
    G = growth(title)
    rest = [x for x in sorted(left) if not any(match(g,x) for g in G)]
    if title=='Mid':
        assert rest==[(59,49,23,48,51)] and match(alternating(),rest[0])
    else:
        assert not rest
    print(title,'rows',len(R),'tables',len(R)*73,'traces',len(D),'bits left',len(left),
          'growth proofs',len(G),'solid',len(left)-len(rest),'alternating',len(rest))
    return len(left)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Use Python with assertions enabled')
    assert audit('Fast')==256 and audit('Mid')==255
    print('traces',counts,'total',sum(counts.values()))
    print('three-edit tables remaining after growth exclusions',0)
