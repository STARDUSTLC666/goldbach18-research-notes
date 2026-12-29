"""Independent finite checks of the Tower17 table. No full tower run."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
code = (ROOT / "table.txt").read_text().strip()
rows = code.split("_")
assert len(rows) == 17 and all(len(row) == 6 for row in rows)

def decode(op):
    return None if op == "---" else (int(op[0]), 1 if op[1] == "R" else -1, ord(op[2]) - 65)

rules = [[decode(row[:3]), decode(row[3:])] for row in rows]
assert [(s,b) for s,row in enumerate(rules) for b,op in enumerate(row) if op is None] == [(14,1)]

def verify_lean():
    src = (ROOT / "src" / "TowerBoot.lean").read_text().split("def tokens")[0]
    data = re.findall(r"^  \| (\d+|_) => (.+)$", src, flags=re.M)
    assert len(data) == 17
    for s, (name, line) in enumerate(data):
        assert name == (str(s) if s < 16 else "_")
        def expected(op):
            if op is None:
                return "none"
            w, d, q = op
            return f"some ({str(w == 1).lower()},{str(d == 1).lower()},{q})"
        assert line == "(" + ",".join(map(expected, rules[s])) + ")"

def walk(cells, start, state, steps):
    h = start
    for _ in range(steps):
        if h < 0 or h >= len(cells):
            raise RuntimeError("outside test buffer")
        op = rules[state][cells[h]]
        if op is None:
            raise RuntimeError("unexpected early halt")
        cells[h], delta, state = op
        h += delta
    return h, state

def startup():
    cells = bytearray(30000)
    origin = 100
    h, state = walk(cells, origin, 0, 47176869)
    assert state == 4 and h - origin == 12243 and cells[h] == 0
    ones = [i - origin for i, bit in enumerate(cells) if bit]
    assert ones == [-45,-44] + list(range(-41,12242,3))
    print("Blank prefix 47176869, E0, head", h-origin, "ones", len(ones))
    h, state = walk(cells, h, state, 2)
    assert h - origin == 12243 and state == 5 and cells[h] == 1
    assert [i - origin for i, bit in enumerate(cells) if bit] == ones + [12243]
    print("Second phase 47176871, F1, head", h-origin, "ones", len(ones)+1)

def expected_small(k, a, x):
    time = 0
    for stage in range(k+1):
        original_x = x
        y, g = 1, 0
        while True:
            time += y*(2*y+3) + g+2
            y *= 2
            if x == 0:
                break
            time += g+y+5
            g += 2
            x -= 1
        assert y == 2**(original_x+1)
        time += a+2
        gap = a + 2*original_x + 5
        if stage == k:
            return time, gap, y
        time += gap + y + 4
        x, a = y-1, gap+1

def test_small(k, a, x):
    t, d, y = expected_small(k,a,x)
    cells = bytearray(10000)
    h = 500
    cells[h] = 1
    left = [0] + [1]*(x+1) + [0]*(a+1) + [1] + [0,0,1]*k + [1]
    for j,b in enumerate(left):
        cells[h-1-j] = b
    h, state = walk(cells,h,5,t)
    assert state == 14 and rules[state][cells[h]] is None
    assert [i-h for i,b in enumerate(cells) if b] == [0] + list(range(d+1,d+y+1))
    print("Small stage", (k,a,x), "time", t, "gap", d, "output", y, "stop O1")

if __name__ == "__main__":
    verify_lean()
    startup()
    for args in [(0,0,0),(0,2,5),(1,1,0),(1,3,2),(2,1,0)]:
        test_small(*args)
