"""Finite cross-check of the two tables. Proofs are in src/*.lean."""
from functools import lru_cache
from math import isqrt

DENSE = ("1RK1RA_0LM0RB_1LB0RC_0RO1LP_0LP1RC_1LM0RF_1LG0LH_1LH1LI_"
         "0RA1RL_0RJ1RE_1RD1RN_1RF0RL_0LG1RB_0RB0RN_---1RM_0LJ1LP")

SQUARE = ("0RA0RK_1RB1LE_1RC0LB_0LP1RO_---1LG_1RF0LM_1LH0LG_0LI0LH_"
          "0RL1RA_0RQ1RJ_0RN0RD_1RL0RF_0RB1LG_1RN1RB_0RM1RJ_0LP1LJ_0RC1LP")


PACKED = ("0RA0RK_1RB1LM_1RC0LB_0LP1RO_0RC1LP_1RF0LM_1LH0LG_0LI0LH_"
          "0RL1RA_0RE1RJ_0RN0RD_1RL0RF_0RB1LG_1RN1RB_0RM1RJ_0LP1LJ")


class Tape:
    def __init__(self, table, state, bit):
        self.ops = {chr(65+i)+str(b): word[b*3:b*3+3]
                    for i, word in enumerate(table.split("_")) for b in (0, 1)}
        self.x = self.t = 0
        self.cells = {}
        self.state = state
        self.bit = bit

    def read(self, pos):
        return self.cells[pos] if pos in self.cells else int(self.bit(pos))

    def slot(self):
        return self.state+str(self.read(self.x))

    def advance(self, t):
        while self.t < t:
            op = self.ops[self.slot()]
            assert op != "---", (self.t, self.x, self.state)
            self.cells[self.x] = int(op[0])
            self.x += 1 if op[1] == "R" else -1
            self.state = op[2]
            self.t += 1


@lru_cache(None)
def trial(n):
    spent = 0
    for d in range(n-1, 0, -1):
        e = d-1
        t = n-d-1
        spent += e+4
        for i in range(t):
            if i % d == e:
                spent += 2*(i+1+e)+9
            else:
                spent += 2*(i+e-i % d)+7
        if n % d == 0:
            return spent+t+4, d-1
        spent += e+t+4


def row(n):
    spent = 0
    for p in range(n-2, 1, -1):
        q = n-p
        left, marker = trial(p)
        spent += left
        if marker:
            spent += p-marker+2+p+5
            continue
        right, marker = trial(q)
        spent += q+2+right
        if marker:
            spent += q-marker+2+p+4+p+5
            continue
        return spent+1, p, q
    return spent+1, None, None


def dense():
    counts = [0, 0]
    for n in range(3, 41):
        seed = {-n, 1-n, 1, 2}
        t, p, q = row(n)
        m = Tape(DENSE, "C", lambda x: x in seed)
        m.advance(1+t)
        counts[p is None] += 1
        if p is None:
            assert m.slot() == "M1"
            state = m.state, m.x
            live = {x for x in seed | set(m.cells) if m.read(x)}
            m.advance(m.t+2)
            assert (m.state, m.x) == state
            assert {x for x in seed | set(m.cells) if m.read(x)} == live
        else:
            assert m.ops[m.slot()] == "---"
            marks = {x-m.x for x in seed | set(m.cells) if m.read(x)}
            assert marks == set(range(-q-2, -1)) | set(range(-p-q-4, -q-3))
        if n in (3, 4, 11, 27, 38):
            print("Dense16", n, 1+t, p, q)
    print("Dense16 count", sum(counts), "halt", counts[0], "repeat", counts[1])


def bits(x):
    if x < 4:
        return x >= 0
    return any(isqrt(x+d) >= 5 and isqrt(x+d)**2 == x+d for d in (13, 14, 17))


def square():
    m = Tape(SQUARE, "A", bits)
    packed = Tape(PACKED, "A", bits)
    for n in range(4, 41, 2):
        t, p, q = row(n)
        assert p is not None
        k = (n-4)//2
        begin = 3 if k == 0 else m.t
        m.advance(begin+n+2+t)
        assert m.x == (k+5)**2-13 and m.slot() == "O1"
        packed.advance(m.t)
        assert (packed.state, packed.x, packed.cells) == (m.state, m.x, m.cells)
        if n in (4, 6, 8, 20, 40):
            print("Square17", n, m.t, m.x, p, q)
    # This artificially loads an odd row after four. It is not the infinite input.
    seed = {0, 1, 2, 3}
    x = 4
    stop = 3
    for n in (4, 27):
        seed.update([x+n, x+n+3, x+n+4])
        x += n+5
        stop += n+2+row(n)[0]
    short = Tape(SQUARE, "A", lambda i: i in seed)
    short.advance(stop)
    assert short.slot() == "E0" and short.ops["E0"] == "---"
    print("Square17 altered rows 4,27", stop, short.x, short.slot())
    packed = Tape(PACKED, "A", lambda i: i in seed)
    packed.advance(stop)
    assert packed.slot() == "M0" and packed.cells == short.cells
    packed.advance(stop+1)
    assert packed.slot() == "B1"
    packed.advance(stop+2)
    assert packed.slot() == "M0" and packed.x == short.x and packed.cells == short.cells
    print("Square16 altered rows 4,27", stop, stop+2, packed.x, packed.slot())


if __name__ == "__main__":
    dense()
    square()
