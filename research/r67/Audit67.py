"""Independent check of both half-tape graph closure and the removed set."""
import ast
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import re
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
root = Path(__file__).resolve().parent
old = root/'R66' if (root/'R66').is_dir() else root.parent/'r66'
d = old
for i in (65,64,63,62):
    d = d/f'R{i}' if (d/f'R{i}').exists() else d.parent/f'r{i}'
sys.path.insert(0, str(d))
from Audit62 import template, action, bounds

FULL = (1 << 73) - 1
cards = [0, 6942884, 7155387]


def parse(txt):
    for part in re.findall(r'def cert\d+ : Cert :=\s*⟨(.*?)⟩\s*\n\n',txt,re.S):
        data = part.replace('⟨','(').replace('⟩',')').replace('some ','').replace('none','None')
        yield ast.literal_eval('('+data.replace('true','1').replace('false','0')+')')


def test_graph(title, cube, p, q, E, N):
    assert p >= 1 and q >= 2 and bounds(p,q)[1] is not None
    tab = template(title,*cube[2:])
    tab[12],tab[20] = map(action,cube[:2])
    def accepted(i, word):
        ends = {i}
        for c in word:
            ends = {j for k in ends for b,j in E[k] if b==c}
        return any((0,k) in E[k] for k in ends)
    s,i,j,_ = N[0]
    assert s == 14 and accepted(i,[]) and accepted(j,[1]*(p+1)+[0]+[1]*(q+1))
    for s,i,j,W in N:
        for (b,t),ks in zip(E[j],W,strict=True):
            w,d,u = tab[2*s+b]
            assert d in 'LR'
            if d == 'R':
                k, = ks
                v,l,r,_ = N[k]
                assert ord(u)-65 == v and r == t and (int(w),i) in E[l]
            else:
                for (c,z),k in zip(E[i],ks,strict=True):
                    v,l,r,_ = N[k]
                    assert ord(u)-65 == v and l == z
                    assert any(a == c and (int(w),t) in E[h] for a,h in E[r])


def remain(title):
    if title == 'Single':
        yield from [(52,25,k,51) for k in (17,37,53)]
        yield from [(52,45,25,51),(48,25,47,41),(45,27,5,45)]
        return
    text = (old/'new'/(title+'Pair66.lean')).read_text()
    A = {}
    for i,j in combinations(range(4),2):
        name = title.lower()+'Pair'+'GKLM'[i]+'GKLM'[j]
        A[i,j] = ast.literal_eval(re.search(r'def '+name+r' \(a : Digit\).*?show List ℕ from (\[.*?\])',text)[1])
    for g,k in product(range(73),repeat=2):
        if g==59 or k==64 or not (A[0,1][g]>>k)&1:
            continue
        for l in range(73):
            if not ((A[0,2][g]&A[1,2][k])>>l)&1:
                continue
            z = A[0,3][g]&A[1,3][k]&A[2,3][l]
            while z:
                b = z & -z
                z -= b
                yield g,k,l,b.bit_length()-1


def audit(i,stem,title):
    masks = Counter()
    count = nodes = 0
    tests = Counter()
    for src in sorted((root/'new').glob(stem+'*Graph67.lean')):
        for cube,p,q,E,N in parse(src.read_text()):
            test_graph(title,cube,p,q,E,N)
            count += 1
            tests[p,q] += 1
            nodes += len(N)
            masks[cube[:4]] |= FULL if cube[-1] is None else 1 << cube[-1]
    assert count == [4,20,95][i]
    rows = {}
    n = 0
    for key in remain(title):
        n += 1
        m = 0
        for pat in product(*[(v,None) for v in key]):
            m |= masks[pat]
        if m:
            rows[key] = m
    txt = (root/'new'/(stem+'Hit67.lean')).read_text()
    data = ast.literal_eval(re.search(r'Rows :=\s*(\[.*?\])',txt,re.S)[1])
    assert rows == dict(data) and len(data)==len(rows)
    if i==0:
        assert n==len(rows)==6 and set(rows.values())=={FULL}
    else:
        assert n*73 == cards[i]
    removed = sum(v.bit_count() for v in rows.values()) if i else 0
    print(stem,'certificates',count,'nodes',nodes,'inputs',sorted(tests.items()))
    print('  covered rows',len(rows),'new removals',removed,'remaining',cards[i]-removed)
    return removed


delta = sum(audit(i,a,b) for i,(a,b) in enumerate([('One','Single'),('Fast','Fast'),('Mid','Mid')]))
left = sum(cards)-delta
assert delta == 4572 and left == 14093699
print('Newly excluded',delta,'remaining',left,'excluded',73**4+2*73**5-left)
