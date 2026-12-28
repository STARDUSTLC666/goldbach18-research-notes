"""Cross-check the 17-state split on an absolute-coordinate tape.

Read all rows from the Lean source. The only unfilled instruction is O0.
The independent clock uses an ordinary descending divisor loop.
"""
from collections import Counter
from math import isqrt
from pathlib import Path
import re


def program():
    src = Path(__file__).with_name("src").joinpath("SplitBase.lean").read_text()
    block = src.split("def table (o : Hole) : Machine 17\n")[1].split("\n\n")[0]
    rows = {}
    option = r"none|o|some \((?:true|false),(?:true|false),\d+\)"
    for i, line in enumerate(block.splitlines()):
        match = re.fullmatch(rf"  \| (\d+|_) => \(({option}),({option})\)", line)
        assert match and match[1] == ("_" if i == 16 else str(i))
        for bit, word in enumerate(match.group(2, 3)):
            if word in ("none", "o"):
                assert (i, bit) == ((4, 1) if word == "none" else (14, 0))
                act = None
            else:
                write, right, state = word[6:-1].split(",")
                act = (write == "true", 1 if right == "true" else -1, int(state))
                assert act[2] < 17
            rows[i, bit] = act
    assert len(rows) == 34
    assert [key for key, op in rows.items() if op is None] == [(4, 1), (14, 0)]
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


def pair(p, q):
    return {-p-1, -p} | set(range(1, q+2))


def verify(rows, p, q):
    bits = pair(p, q)
    head, state = 0, 1
    gates = {}
    if p == 1:
        expected, end, where = 1, 4, -1
        result = bits.copy()
        tag = "boundary"
    else:
        full = set(range(-p-1, 0)) | set(range(1, q+2))
        u, a = trial(p)
        gates[u] = -a
        if a:
            expected = u+(p-a+2)+(p+5)
            tag = "left"
        else:
            v, b = trial(q)
            joint = u+q+2+v
            gates[joint] = q+2-b
            if b:
                expected = joint+(q-b+2)+(p+4)+(p+5)
                tag = "right"
            else:
                expected = joint+1
                tag = "success"
        if tag == "success":
            end, where, result = 14, q+3, full
        else:
            end, where = 1, -1
            result = {i-1 for i in pair(p-1, q+1)}
    for step in range(expected):
        if step in gates:
            assert (state, head, bits) == (3, gates[step], full)
        action = rows[state, head in bits]
        assert action is not None, (p, q, step)
        write, displacement, state = action
        (bits.add if write else bits.discard)(head)
        head += displacement
    assert (state, head, bits) == (end, where, result), (p, q, tag, expected)
    if tag in ("success", "boundary"):
        assert rows[state, head in bits] is None
    return tag, expected


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    rows = program()
    print("O0 left undefined for cross-check")
    print(encode(rows))
    counts = Counter()
    moves = 0
    for p in range(1, 25):
        for q in range(2, 25):
            tag, t = verify(rows, p, q)
            counts[tag] += 1
            moves += t
    print("p=1..24, q=2..24", sorted(counts.items()), "moves", moves)
    for p, q in [(2, 2), (8, 2), (7, 3), (9, 5), (5, 9), (25, 2), (29, 31)]:
        print(p, q, *verify(rows, p, q))


if __name__ == "__main__":
    main()
