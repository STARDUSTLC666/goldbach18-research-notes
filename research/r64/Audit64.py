"""Replay the R64 cuts in absolute coordinates. Independent of Lean's bit counts."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import ast
import re
import sys

here = Path(__file__).resolve().parent
prev = here/'R63' if (here/'R63').exists() else here.parent/'r63'
last = prev/'R62' if (prev/'R62').exists() else here.parent/'r62'
sys.path.insert(0, str(last))
from Audit62 import template, action, run, check, bounds, prime

letters = 'GKLM'
slots = [12,20,22,24]
pairs = list(combinations(range(4),2))
counts = Counter()


def drift(m, s, tape, right, period, width):
    assert period > 0
    sign = 1 if right else -1
    keep = lambda t, h: {x-h for x in t if sign*(x-h) >= -width}
    old = keep(tape,0)
    h, state = 0, s
    tape = set(old)
    for _ in range(period):
        assert sign*h >= -width
        w, d, t = m[2*(ord(state)-65)+(h in tape)]
        assert w in '01'
        (tape.add if w == '1' else tape.discard)(h)
        h += 1 if d == 'R' else -1
        state = t
    assert sign*h >= 0 and state == s and keep(tape,h) == old


def early(m, p, q, n, a, b, j):
    assert run(m,p,q,n)[:2] == run(m,a,b,j)[:2]
    if (p,q) == (a,b):
        assert n != j
        return
    S, T = p+q, a+b
    u = bounds(p,q)[1]
    if (S-T)%2 or (u is not None and u < bounds(a,b)[0]):
        return
    assert S<T or (S==T and a<p)
    assert not any(prime(i) and prime(T-i) for i in range(a+1, (p if S==T else T-2)+1))
    assert n<=j or run(m,p,q,n-j)[:2] != run(m,a,b,0)[:2]


def replay(text, base, indices):
    seen = set()
    for key, kind, tail in re.findall(r'\(\(([\d,]+)\),\.(early|drift|stop) ([^\n]+)',text):
        row = tuple(map(int,key.split(',')))
        assert len(indices) == len(row) and row not in seen
        seen.add(row)
        machine = base.copy()
        for i, v in zip(indices,row):
            machine[slots[i]] = action(v)
        args = list(map(int,re.findall(r'-?\d+',tail)))
        if kind == 'drift':
            p,q,n,k,j = args
            assert ('true' in tail) != ('false' in tail)
            drift(machine,*run(machine,p,q,n)[:2],'true' in tail,k,j)
        elif kind == 'early':
            early(machine,*args)
        else:
            check(machine,kind,args)
        counts[kind] += 1
    assert len(seen) == text.count('),.')
    return seen


def inspect(title):
    base = template('Single' if title=='One' else title)
    base[12] = base[20] = '???'
    current = {}
    for i,j in pairs:
        t = (prev/'new'/(title+letters[i]+letters[j]+'63.lean')).read_text()
        bitrows = ast.literal_eval(re.search(r'show List ℕ from (\[.*?\])',t)[1])
        current[i,j] = {(x,y) for x,r in enumerate(bitrows) for y in range(73) if r>>y&1}

    def change(tag):
        text = (here/'new'/(title+tag+'64.lean')).read_text()
        network = current.copy()
        table = base.copy()
        if tag=='G':
            table[12] = action(59)
        if tag=='K':
            table[20] = action(64)
        for i,j in pairs:
            key = title.lower()+tag+letters[i]+letters[j]
            if 'def '+key+'Cases' not in text:
                continue
            entries = text.split('def '+key+'Cases')[1].split('theorem')[0]
            removed = replay(entries, table, (i,j))
            assert removed <= network[i,j]
            network[i,j] = network[i,j] - removed
            masks = ast.literal_eval(re.search('def '+key+r' \(a : Digit\).*?show List ℕ from (\[.*?\])',text)[1])
            assert masks == [sum(1<<y for x,y in network[i,j] if x==a) for a in range(73)]
        return network

    current = change('Base')
    parts = {t:set() for t in ['G','K','all']}
    alt = {t:change(t) for t in 'GK'}
    alt['all'] = current
    for (g,k),(l,m) in product(current[0,1],current[2,3]):
        row = g,k,l,m
        assert (g,k) != (59,64)
        tag = 'G' if g==59 else ('K' if k==64 else 'all')
        if all((row[i],row[j]) in alt[tag][i,j] for i,j in pairs):
            parts[tag].add(row)
    for tag in 'GK':
        text = (here/'new'/(title+tag+'More64.lean')).read_text()
        removed = replay(text, base, range(4))
        assert removed <= parts[tag]
        before = len(parts[tag])
        parts[tag] -= removed
        print(title,tag,'unchanged',before,'minus',len(removed),'leaves',len(parts[tag]))
    print(title,'four',len(parts['all']))
    weight = 1 if title=='One' else 73
    return [weight*len(s) for s in parts.values()]


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Use Python with assertions enabled')
    result = [inspect(s) for s in ('One','Fast','Mid')]
    assert result[0][:2] == [0,0]
    g,k,f = map(sum,zip(*result))
    assert g+k == 93367 and f == 17404203
    print('traces',counts,'total',sum(counts.values()))
    print('three',g+k,'four',f,'total',g+k+f)
    print('new exclusions',42474105-(g+k+f),'excluded at least',147*73**4-(g+k+f))
