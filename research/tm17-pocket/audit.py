"""Independent finite checks in absolute coordinates. See Lean for universal claims."""
from pathlib import Path
from itertools import combinations, product

letters = "ABCDEFGHIJKLMNOPQ"
raw = Path(__file__).with_name("table.txt").read_text().strip().split("_")
assert len(raw) == 17 and all(len(row) == 6 for row in raw)
table = {(s, value): (int(bit), 1 if d == "R" else -1, nxt)
         for s, row in zip(letters, raw)
         for value, (bit, d, nxt) in enumerate([row[:3], row[3:]])}


def first(state, marked, limit=300):
    h, tape = 0, set(marked)
    for t in range(limit + 1):
        if state == "M" and h in tape and h+1 not in tape and h+5 in tape:
            p, q = h-min(tape), max(tape)-h-2
            if p >= 2 and q >= 3 and (p+q) % 2 == 0 and tape == (
                {h-p} | set(range(h-p+2, h+1)) | set(range(h+2, h+q+3))
            ):
                return t, p, q
        bit, d, state = table[state, h in tape]
        (tape.add if bit else tape.discard)(h)
        h += d


def check():
    times = {}
    expected = {
        "A": [75, 83, 85, 99, 101, 107], "C": [99, 115],
        "H": [85, 91, 101, 107, 109, 125], "I": [93, 107, 109, 123],
        "K": [75], "L": [101, 117], "O": [107, 123], "Q": [99, 115]
    }
    for s in letters:
        won = []
        for m in range(128):
            u = {i-3 for i in range(7) if m >> i & 1}
            y = first(s, u)
            if y is not None:
                t, p, q = y
                assert (p, q) == (3, 3) and {-3, 3} <= u and len(u) >= 4
                won.append(m)
                times[s, m] = t
        assert won == expected.get(s, [])
    assert len(times) == 25 and max(times.values()) == 116
    print("radius 3, 2176 starts, 25 hits within 300 steps, maximum first hit at 116")
    for s in letters:
        for ij in combinations(range(-6, 7), 2):
            assert first(s, ij) is None
    print("two marks, radius 6, 1326 starts, no hit within 300 steps")
    for y in [("D", [-26], 20623, 23), ("D", [-7, -4], 212, 5),
              ("D", [-4, -2, 4], 47, 3), ("A", [-3, -2, 2, 3], 42, 3),
              ("D", [-5, -4, -2], 80, 3)]:
        s, u, t, p = y
        assert first(s, u, t) == (t, p, 3)
        print(s, u, "at", t, "->", (p, 3))
    for bits, dirs, mask in [("11010", "RRRRR", {-5, -4, -2}),
                             ("110001110", "RRRRRRLLL", {-3, -2, 2, 3})]:
        h, tape = 0, set()
        for bit, d in zip(bits, dirs):
            (tape.add if bit == "1" else tape.discard)(h)
            h += 1 if d == "R" else -1
        assert {i-h for i in tape} == mask
        print("preparation", bits, dirs, sorted(mask))
    # Arbitrary external write/move choices, even inconsistent ones.
    # Distinct final tapes are translated to put the new head at zero.
    shapes = {()}
    for t in range(6):
        found = [(s, u, y) for u in sorted(shapes) for s in letters
                 if (y := first(s, u)) is not None]
        print("preparation length", t, "hits within 300 steps", found)
        assert found == ([] if t < 5 else [("D", (-5, -4, -2), (80, 3, 3))])
        shapes = {tuple(sorted(i-d for i in ((set(u)-{0}) | w)))
                  for u, d, w in product(shapes, [-1, 1], [set(), {0}])}


if __name__ == "__main__":
    check()
