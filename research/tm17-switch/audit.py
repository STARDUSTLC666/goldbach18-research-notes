"""Direct absolute-coordinate checks. Infinite statements are proved in src/."""
from collections import Counter
from pathlib import Path

ROWS = (Path(__file__).parent / "label.txt").read_text().strip().split("_")
assert len(ROWS) == 17
RULES = {chr(65+i)+str(b): row[3*b:3*b+3]
         for i, row in enumerate(ROWS) for b in (0, 1)}
assert [slot for slot, op in RULES.items() if op == "---"] == ["C1"]


def simulate(initial, symbol, limit):
    # Only locations different from the given infinite original are stored.
    diff, state, head = set(), initial, 0
    for tick in range(limit+1):
        def bit(i):
            return bool(symbol(i)) ^ (i in diff)
        slot = state+str(int(bit(head)))
        yield tick, head, slot, bit, diff
        op = RULES[slot]
        if op == "---":
            return
        if op[0] == str(int(symbol(head))):
            diff.discard(head)
        else:
            diff.add(head)
        head += 1 if op[1] == "R" else -1
        state = op[2]


def entry(n, h, bit):
    return {i for i in range(-n, 7) if bit(h+i)} == {-n, 1-n, 3-n, 0, 5, 6}


def header(s, b, n, t, h):
    def symbol(i):
        return i in (-4, -2, 2) or (i == 0 and b) or (i >= 5 and i % 4 in (1, 2))
    markers = []
    for tick, pos, key, bit, diff in simulate(s, symbol, 4000000):
        if tick == t:
            assert pos == h and key == "B1" and entry(n, h, bit)
            assert all(i <= h+6 for i in diff) and (h % 4 == 0)
        if tick >= t and key == "B1" and pos == h+4*len(markers):
            if entry(n+4*len(markers), pos, bit):
                markers.append(tick)
                if len(markers) == 8:
                    break
    assert len(markers) == 8 and markers[0] == t
    print(s, int(b), "first", n, "times", *markers)
    return [x-t for x in markers]


def background():
    counts, peak = Counter(), (0, 0, "")
    for phase in range(4):
        times = []
        for s in "ABCDEFGHIJKLMNOPQ":
            odd = None
            for t, h, slot, bit, diff in simulate(s, lambda i: (i+phase) % 4 >= 2, 2239):
                if slot == "B1" and entry(11, h, bit):
                    odd = t
                if (phase, s) in ((2, "M"), (3, "B")) and t == 2:
                    assert h == 0 and not diff and slot[0] == s
                    break
            if slot == "C1":
                times.append(str(t))
                peak = max(peak, (t, phase, s))
                if t < 1597:
                    counts["early"] += 1
                else:
                    assert odd == t-1597
                    counts["odd"] += 1
            else:
                assert t == 2
                counts["cycle"] += 1
                times.append("loop")
        print(phase, *times)
    assert counts == {"early": 32, "odd": 34, "cycle": 2}
    assert peak == (2238, 2, "J")
    print("last", *peak)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    assert header("P", False, 8, 102, 4) == header("O", True, 8, 110, 4)
    assert header("P", True, 10, 298, 8) == header("E", True, 10, 300, 8)
    background()
