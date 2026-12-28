"""Independent finite checks. Run python3 audit.py in the package directory."""
from pathlib import Path
from math import isqrt

label = Path(__file__).with_name("README.md").read_text().split("```text\n", 1)[1].splitlines()[0]
assert len(label.split("_")) == 17 and label.endswith("---1RP")
rows = {
    10: [(7, 3)],
    14: [(11, 3), (7, 11)],
    22: [(19, 3), (13, 13), (7, 23)],
    36: [(31, 5), (23, 17), (13, 31), (7, 41)],
}

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))

def step_table(action):
    moves = {}
    for state, row in enumerate((label[:-6] + action + "1RP").split("_")):
        for bit in (0, 1):
            raw = row[3*bit:3*bit+3]
            if raw != "---":
                x, y, z = raw
                moves[state, bit] = int(x), 1 if y == "R" else -1, ord(z) - 65
    assert len(moves) == 33 and (4, 1) not in moves
    return moves

def replay(action, n, expected):
    moves = step_table(action)
    head, state = 0, 1
    ones = {1-n, 2-n, 1, 2}
    reports = []
    for ticks in range(1_000_000):
        bit = int(head in ones)
        if (state, bit) == (16, 0):
            assert len(reports) < len(expected)
            p, q = expected[len(reports)]
            assert p + q == n + 4*len(reports) and prime(p) and prime(q)
            assert {x-head for x in ones} == {-1, *range(-q-3, -2), *range(-q-p-5, -q-4)}
            reports.append((ticks, p, q))
        if (state, bit) not in moves:
            assert (state, bit) == (4, 1) and len(reports) == len(expected)
            print(action, n, reports, ticks, "E1")
            return
        write, delta, state = moves[state, bit]
        (ones.add if write else ones.discard)(head)
        head += delta
    raise RuntimeError("audit step budget exhausted")

print("Q0 input [(ticks, left_prime, right_prime), ...] halt_ticks outlet")
for action in ("0RE", "0RM", "0RN", "1LG", "1LJ", "1LK", "1RP"):
    for n, expected in rows.items():
        replay(action, n, expected)

