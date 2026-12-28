"""Finite checks. No part of the Lean proofs uses this program."""
from math import isqrt
from pathlib import Path

raw = Path(__file__).with_name('README.md').read_text().split("```text\n", 1)[1].splitlines()[0]
assert len(raw.split('_')) == 17
moves = {}
for i, row in enumerate(raw.split('_')):
    for j in (0, 1):
        x, y, z = row[3*j:3*j+3]
        if x != '-':
            moves[2*i+j] = (int(x), 1 if y == 'R' else -1, ord(z) - 65)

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

def trial(p,q):
    state, h, tape = 1, 0, pair(p,q)
    tx, a = cost(p)
    ty, b = cost(q)
    assert not a
    end = tx + q + 2 + ty + q + 4 - b + 2*p + 9
    timing = 0
    while timing<30_000_000:
        if b and timing==end:
            assert state==1 and {x-h for x in tape}==pair(p-1,q+1)
            print(p, q, 'return', p-1, q+1, timing)
            return
        k = 2*state+int(h in tape)
        if k not in moves:
            assert not b and k==18
            print(p, q, 'J0', timing)
            return
        bit, delta, state = moves[k]
        (tape.add if bit else tape.discard)(h)
        h += delta
        timing += 1
    raise RuntimeError('budget')

for p in (3, 5, 7, 11, 17):
    for q in (3,5,7,9,11,15,21,25,27):
        trial(p,q)
trial(139,9)

