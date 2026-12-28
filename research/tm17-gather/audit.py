"""Independent, finite checks by single-cell simulation. No Lean dependencies."""
from pathlib import Path

raw = Path(__file__).with_name('README.md').read_text().split("```text\n", 1)[1].splitlines()[0]
assert len(raw.split('_')) == 17
moves = {}
for i, row in enumerate(raw.split('_')):
    for j in (0, 1):
        x, y, z = row[3*j:3*j+3]
        if x != '-':
            moves[2*i+j] = (int(x), 1 if y == 'R' else -1, ord(z) - 65)
assert len(moves) == 33 and 8 not in moves

def cost(n):
    t = 0
    for d in range(n-1, 0, -1):
        e, b = d-1, n-d-1
        t += e+4
        for i in range(b):
            t += 2*(i+1+e)+9 if i%d == e else 2*(i+1+(e-i%d-1))+7
        if n%d == 0:
            return t + b + 4, e
        t += e+b+4
    raise ValueError(n)

def pair(p, q):
    return {-p-1, -p, *range(1, q+2)}

def one_pair(p,q):
    state, h, tape = 1, 0, pair(p,q)
    tx, a = cost(p)
    ty, b = cost(q)
    if a:
        t = tx+(p+5 if a==1 else p+4-a)+p+7
    elif b:
        assert q != 4
        t = tx+q+2+ty+q+4-b+p+4+p+7
    else:
        assert q%2 == 1
        t = tx+q+2+ty+3*q*q+41*q+92
    for _ in range(t):
        bit, delta, state = moves[2*state+int(h in tape)]
        (tape.add if bit else tape.discard)(h)
        h += delta
    rel = {x-h for x in tape}
    if a or b:
        assert state==1 and rel==pair(p-1,q+1)
        return False,t
    assert state==4 and 0 not in rel
    assert rel=={*range(-q-9,-2),*range(-p-q-11,-q-10)}
    return True,t

def check_row(n):
    elapsed=0
    for q in range(3,n-1):
        p=n-q
        success,t=one_pair(p,q)
        if n==148:
            print('pair',p,q,'after',elapsed,'cost',t)
        elapsed+=t
        if success:
            print('row',n,'first',p,q,'E0 at',elapsed)
            return
    raise RuntimeError(n)

for n in range(6,50,2):
    check_row(n)
check_row(148)
# Cover the exceptional left marker 1 and the last p=2 transition separately.
for p,q in [(4,8),(2,6),(2,8),(3,9),(13,25),(139,9)]:
    success,t=one_pair(p,q)
    assert not success
    print('return',p,q,'to',p-1,q+1,'cost',t)
