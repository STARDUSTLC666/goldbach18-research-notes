"""Cross-check the finite examples on a sparse absolute tape. No Lean imports."""
from pathlib import Path
import re

here = Path(__file__).resolve().parent
key = 'HABEFGDIJKLMNOPQRX'
rows = (here / 'table0.txt').read_text().strip().split('_')
assert len(rows) == len(key) and all(len(r) == 6 for r in rows)
rules = {}
for q, row in zip(key, rows):
    for b, a in enumerate([row[:3], row[3:]]):
        if a == '---':
            continue
        w, d, target = a
        assert w in '01' and d in 'LR'
        rules[q, b] = (int(w), 1 if d == 'R' else -1, key[ord(target)-65])
assert len(rules) == 35 and ('X', 0) not in rules
src = (here / 'src/Polarity.lean').read_text()
pattern = r'\| (\w), (\w+) => some \((\w+),(\w+),(\w)\)'
from_lean = {(s, int(b=='true')): (int(w=='true'), 1 if d=='true' else -1, nxt)
             for s, b, w, d, nxt in re.findall(pattern, src)}
assert rules == from_lean and '| X, false => none' in src
numbering = (here / 'src/FinGate.lean').read_text().split('def name')[0]
assert re.findall(r'\| (\w) => (\d+)', numbering) == [(q,str(i)) for i,q in enumerate(key)]

def simulate(table, start, initial, steps):
    cells, h, state = set(initial), 0, start
    for t in range(steps+1):
        b = int(h in cells)
        action = table.get((state,b))
        yield t, state, h, cells.copy(), b, action
        if action is None:
            return
        w, delta, state = action
        (cells.add if w else cells.discard)(h)
        h += delta

def relative(h, cells):
    return {i-h for i in cells}

def row(p):
    return set(range(2-p,1)) | {2,3,4}

fused = {(q,b):(w,d,'D' if z=='X' else z) for (q,b),(w,d,z) in rules.items() if q!='X'}
assert len(fused)==34
observed = (here / 'src/Observed.lean').read_text()
word = int(re.search(r'def word : ℕ := (\d+)', observed)[1])
value = 0
limit = 250_000
other = simulate(fused,'H',[],limit)
for t,q,h,cells,b,act in simulate(rules,'H',[],limit):
    u,r,g,other_cells,c,alt = next(other)
    assert (u,g,other_cells,c,alt[:2]) == (t,h,cells,b,act[:2])
    assert r==('D' if q=='X' else q)
    if t<381:
        value += (4*b + 2*(act[1]==1) + act[0]) << (3*t)
    if t==246:
        assert q=='M' and relative(h,cells)==row(4)
        print('H startup at t=246:',q,sorted(relative(h,cells)))
assert t==limit and value==word
print('381 octal digits match Observed.lean')
print('18 and fused 17 agree on writes and directions for', limit, 'steps')
t,q,h,cells,b,act = list(simulate(rules,'D',[],246))[-1]
assert t==11 and (q,b,act)==('X',0,None)
print('alternative D startup halts prematurely at t=11')

# Synthetic exit configurations. Neither sample is a counterexample.
for n in range(8,401,2):
    for failed in [False, True]:
        marks = set(range(2,n)) if failed else set(range(2,n-1)) | {n,n+1}
        for t,q,h,cells,b,act in simulate(rules,'M',marks,n+40):
            if act is None or (t and q=='M'):
                break
        if failed:
            assert (q,b,act)==('X',0,None)
            assert relative(h,cells)==set(range(-n,-1))
        else:
            assert q=='M' and relative(h,cells)==row(n-2)
        if n==8:
            print('synthetic n=8', 'failure' if failed else 'advance', 'after',t,
                  'moves:',q,sorted(relative(h,cells)))
print('197 synthetic pairs of exits agree, even n=8..400')

# Read each Fin table independently and locate its first mismatched move.
examples = (here / 'src/Boundary.lean').read_text()
for name, count, start, length, missing in [('near17',17,6,173,1),
        ('total16',16,0,126,0), ('near16',16,5,120,1)]:
    section = examples.split('def '+name+' : Machine ')[1].split('\ntheorem')[0]
    rows = re.findall(r'\| (\w+), (\w+) => (.*)', section)
    assert len(rows)==2*count
    table={}
    for i,b,result in rows:
        if result=='none':
            continue
        w,d,z = re.fullmatch(r'some \((\w+),(\w+),(\d+)\)',result).groups()
        table[(count-1 if i=='_' else int(i)),int(b=='true')] = (
            int(w=='true'),1 if d=='true' else -1,int(z))
    assert len(table)==2*count-missing
    for t,q,h,cells,b,act in simulate(table,start,[],length+1):
        digit=(word >> (3*t)) & 7
        if act is None or act[:2]!=(digit & 1,1 if digit & 2 else -1):
            break
    assert t==length
    print(name, 'matched moves', t, 'missing slots', missing,
          'first difference', 'halt' if act is None else 'action')
