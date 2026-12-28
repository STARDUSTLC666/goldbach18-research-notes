"""Independently parse the Lean table and compare the exact times and tapes."""
from collections import Counter
from math import isqrt
from pathlib import Path
import re
import Long17


def program():
    src = Path(__file__).with_name("src").joinpath("LongBase.lean").read_text()
    block = src.split("def table : Machine 17\n")[1].split("\n\n")[0]
    rows = {}
    option = r"none|some \((?:true|false),(?:true|false),\d+\)"
    for i, line in enumerate(block.splitlines()):
        match = re.fullmatch(rf"  \| (\d+|_) => \(({option}),({option})\)", line)
        assert match and match[1] == ("_" if i == 16 else str(i))
        for bit, word in enumerate(match.group(2, 3)):
            if word == "none":
                assert (i, bit) == (4, 1)
                act = None
            else:
                write, right, state = word[6:-1].split(",")
                act = (write == "true", 1 if right == "true" else -1, int(state))
                assert act[2] < 17
            rows[i, bit] = act
    assert len(rows) == 34
    assert [key for key, op in rows.items() if op is None] == [(4, 1)]
    return rows


def encode(rows):
    def show(act):
        if act is None:
            return "---"
        w, d, s = act
        return str(int(w)) + ("R" if d > 0 else "L") + chr(65+s)
    return "_".join(show(rows[s, 0])+show(rows[s, 1]) for s in range(17))


def prime(n):
    return n > 1 and all(n % j for j in range(2, isqrt(n)+1))


def trial(n):
    cost = 0
    for d in range(n-1, 0, -1):
        t = n-d-1
        cost += d+3
        for i in range(t):
            b = d-1-i%d
            cost += 2*(i+b)+7 if b else 2*(i+d)+9
        if n % d == 0:
            assert (d == 1) == prime(n)
            return cost+t+4, d-1
        cost += n+2
    raise ValueError(n)


def verify(rows, p, q):
    start = {-p-1, -p} | set(range(1, q+1))
    checkpoints = {}
    if p == 1:
        expected, stop, tag = 1, 4, 'boundary'
        result = {x+1 for x in start}
    else:
        stop = 1
        u, a = trial(p)
        checkpoints[u] = (3,Long17.hit(p, a+1, q))
        if a:
            expected, tag = u+5*(a-1)+2*p+12, 'left'
            result = Long17.pair(p-1, q+1)
        else:
            v, b = trial(q)
            joint = u+q+3+v
            checkpoints[u+q+3] = (1,Long17.rt(p,q))
            checkpoints[joint] = (3,Long17.right(p,q,b+1))
            if b:
                expected, tag = joint+5*(b-1)+2*p+q+11, 'right'
                result = Long17.pair(p-1, q) | {q+2}
                assert result != Long17.pair(p-1, q+1)
            else:
                expected, tag = joint+2*(p+q)+15, 'success'
                result = Long17.pair(p+q,2)
    state, head = 1, 0
    for t in range(expected):
        if t in checkpoints:
            assert (state, {x-head for x in start}) == checkpoints.pop(t), (p, q, t)
        write, shift, state = rows[state, head in start]
        (start.add if write else start.discard)(head)
        head += shift
    assert not checkpoints
    assert (state, {x-head for x in start}) == (stop, result), (p,q,expected)
    if p == 1:
        assert rows[state, head in start] is None
    return tag, expected


def block(p, q):
    assert all(not prime(j) for j in range(q, q+p))
    distance = sum(not prime(i) for i in range(2,p+1))
    for t,h,slot,bits in Long17.replay('B', Long17.pair(p,q), 20000000):
        if slot == 'B0':
            clean = {x-h for x in bits}
            assert all(clean != Long17.pair(i,p+q-i) for i in range(1,p))
    assert slot == 'E1'
    n = q+distance
    assert {x-h for x in bits} == {-1,0} | set(range(2,n+2)) | set(range(n+3,n+3+p-1-distance))
    print('Blocked', p, q, 'terminal gap', n+2, 'time', t)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    rows = program()
    assert encode(rows) == Long17.TABLE
    print('17 Lean rows checked against Long17.py')
    counts = Counter()
    moves = 0
    for p in range(1, 25):
        for q in range(2, 25):
            tag, t = verify(rows, p, q)
            counts[tag] += 1
            moves += t
    print('p=1..24 q=2..24', sorted(counts.items()), 'moves', moves)
    for p,q in [(2,2), (3,9), (4,8), (89,9)]:
        print('Test',p,q,*verify(rows,p,q))
    for p,q in [(2,8),(3,25),(5,91),(7,115)]:
        block(p,q)
