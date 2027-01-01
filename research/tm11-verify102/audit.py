"""Run python3 audit.py. Independent finite test of Verify11.

Use integer head coordinates and a set of marked cells. Parse table.txt,
cross-check its literal form against VerifyBase.lean, then execute it.
Timing predictions use arithmetic sums over completed divisor passes,
not step counting in the proof or a Lean process.
"""
from pathlib import Path
from math import isqrt
import re

if not __debug__:
    raise RuntimeError("Enable Python assertions")

ROOT = Path(__file__).resolve().parent
LABELS = "ABCDEFGHIJK"
RAW = (ROOT / "table.txt").read_text().strip().split("_")
assert len(RAW) == len(LABELS) and all(len(row) == 6 for row in RAW)


def decode(code):
    if code == "---":
        return None
    assert re.fullmatch(r"[01][LR][A-K]", code)
    return int(code[0]), 1 if code[1] == "R" else -1, LABELS.index(code[2])


TABLE = tuple((decode(row[:3]), decode(row[3:])) for row in RAW)
assert [(s, b) for s in range(11) for b in range(2) if TABLE[s][b] is None] == [(3, 0)]


def literal(op):
    if op is None:
        return "none"
    bit, direction, state = op
    return f"some ({str(bool(bit)).lower()},{str(direction > 0).lower()},{state})"


def crosscheck():
    lean = (ROOT / "src" / "VerifyBase.lean").read_text()
    rows = lean.split("def table : Machine 11", 1)[1].split("def code", 1)[0]
    expected = []
    for i, (a, b) in enumerate(TABLE):
        tag = i if i < 10 else "_"
        expected.append(f"| {tag} => ({literal(a)},{literal(b)})")
    assert rows.split() == " ".join(expected).split()
    print("Verified all 22 table entries against VerifyBase.lean")


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def proper(n):
    return next(d for d in range(n // 2, 0, -1) if n % d == 0)


def cost(n):
    # Divisor d uses t = n-d-1 updates. The ordinary update costs
    # 2*d*(1+floor(i/d))+5. Each wrapped update adds 2*d+2 more.
    total = n + 3
    for d in range(n - 1, 0, -1):
        t = n - d - 1
        turns, tail = divmod(t, d)
        floors = d * turns * (turns - 1) // 2 + turns * tail
        total += d + 3 + t * (2 * d + 5) + 2 * d * floors + (2 * d + 2) * turns
        if n % d == 0:
            return total + t + 4
        total += n + 2
    raise AssertionError(n)


def simulate(seq, guard=True):
    tape = {-1} if guard else set()
    right = 0
    for n in seq:
        assert guard and n >= 2
        right += n + 2
        tape.add(right - 1)
    original = tape.copy()
    assert len(original) == len(seq) + int(guard)
    head = state = steps = 0

    def move():
        nonlocal head, state, steps
        op = TABLE[state][head in tape]
        if op is None:
            return False
        w, delta, state = op
        if w:
            tape.add(head)
        else:
            tape.discard(head)
        head += delta
        steps += 1
        return True

    base = 0
    for index, n in enumerate(seq):
        assert (state, head, tape) == (0, base, original)
        target = steps + cost(n)
        # Stop at the first visit to D. Predicted time only limits
        # this independent search in case of a broken transition.
        while state != 3:
            assert steps < target + 1 and move()
        assert steps == target and tape == original
        divisor = proper(n)
        assert head == base + n + 2 - divisor
        assert min(x - head for x in tape if x >= head) + 1 == divisor
        if not prime(n):
            assert divisor > 1 and not move() and steps == target
            return index, steps, head, divisor
        assert divisor == 1 and move()
        base += n + 2
        assert (state, head, tape) == (0, base, original)
    for _ in range(4100):
        assert move()
    assert state == 2 and head == base + 4098
    assert tape == original | set(range(base + 2, base + 4098))
    return None, steps - 4100, base, None


def main():
    crosscheck()
    assert simulate([], False) == (None, 0, 0, None)
    assert simulate([]) == (None, 0, 0, None)
    print("Blank and empty guarded tape drift checked for 4100 steps each")
    total = 0
    for n in range(2, 65):
        result = simulate([n])
        assert result[0] == (None if prime(n) else 0)
        total += result[1]
    print("Single entries 2..64, total steps through test boundaries", total)
    for seq in [[2, 3, 5, 9, 7], [2, 2, 3, 3, 7, 3, 4, 8], [23, 17, 11, 49, 2]]:
        result = simulate(seq)
        assert result[0] == next(i for i, n in enumerate(seq) if not prime(n))
        print("Stream", seq, "first rejection (index, steps, head, divisor)", result)
    for p in range(2, 13):
        for q in range(2, 13):
            failed, *_ = simulate([p, q])
            assert (failed is None) == (prime(p) and prime(q))
    print("All 121 ordered pairs in 2..12 checked")
    # Same first three even sums. The last supplied pair differs.
    rejected = simulate([2, 2, 3, 3, 2, 6])
    accepted = simulate([2, 2, 3, 3, 3, 5])
    assert rejected[0] == 5 and accepted[0] is None
    print("Same sums 4,6,8. Final pair 2+6 rejected", rejected, "3+5 passed", accepted)
    seq = []
    for n in range(4, 50, 2):
        # Bounded Goldbach search is performed outside the machine.
        p = next((d for d in range(n - 2, 1, -1) if prime(d) and prime(n - d)), 2)
        seq.extend((p, n - p))
    count = len(seq) // 2
    failed, steps, head, _ = simulate(seq)
    assert failed is None and head == count * count + 7 * count
    print("External certificates for 4..48, rows", count, "steps", steps, "head", head)
    print("Finite checks passed")


if __name__ == "__main__":
    main()
