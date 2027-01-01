"""Finite regression for Count16. Execute raw TM moves on absolute coordinates.

No Lean process, proof output, trial cost, candidate recurrence, or transition
shortcut is used. A separate bounded enumeration supplies expected results.
"""
from pathlib import Path
from math import isqrt
import re

if not __debug__:
    raise RuntimeError("Python assertions are required")

ROOT = Path(__file__).resolve().parent
LETTERS = "ABCDEFGHIJKLMNOP"
RAW = (ROOT / "table.txt").read_text().strip().split("_")
assert len(RAW) == 16 and all(len(row) == 6 for row in RAW)
START = LETTERS.index("I")
STOP = LETTERS.index("E")


def decode(word):
    if word == "---":
        return None
    assert re.fullmatch(r"[01][LR][A-P]", word)
    return int(word[0]), 1 if word[1] == "R" else -1, LETTERS.index(word[2])


TABLE = tuple((decode(row[:3]), decode(row[3:])) for row in RAW)


def literal(op):
    if op is None:
        return "none"
    bit, direction, state = op
    return f"some ({str(bool(bit)).lower()},{str(direction > 0).lower()},{state})"


def crosscheck():
    lean = (ROOT / "src" / "ThreeBase.lean").read_text()
    rows = lean.split("def table : Machine 16", 1)[1].split("def code", 1)[0]
    expected = []
    for i, (a, b) in enumerate(TABLE):
        tag = i if i < 15 else "_"
        expected.append(f"| {tag} => ({literal(a)},{literal(b)})")
    assert rows.split() == " ".join(expected).split()
    missing = [(s, b) for s in range(16) for b in range(2) if TABLE[s][b] is None]
    assert missing == [(STOP, 0)]
    print("Verified all 32 raw moves against ThreeBase.lean. Initial state I, halt E0.")


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def ordered(n):
    return [(p, n - p) for p in range(n - 2, 1, -1) if prime(p) and prime(n - p)]


def simulate(n, gaps, expect_drift=False):
    stop = n + 4
    tail = set()
    for c in gaps:
        stop += c + 2
        tail.add(stop)
    tape = {-1, 0, n + 1, n + 4} | tail
    assert len(tape) == 4 + len(gaps)
    head = steps = 0
    state = START
    previous = None
    reports = []
    while steps < 50_000_000:
        # In the raw table the accepting right trial enters I from D1.
        # Looking only for I at n+5 would include internal H0 returns.
        if head == n + 5 and state == START and previous == LETTERS.index("D"):
            fixed = {-1, 0, n + 4} | tail
            assert fixed <= tape and len(tape) == len(fixed) + 1
            pivot, = tape - fixed
            p = pivot - 2
            reports.append((p, n - p))
        op = TABLE[state][head in tape]
        if op is None:
            assert not expect_drift
            assert (state, head) == (STOP, 2)
            assert tape == {-1, 0, 3, n + 4} | tail
            return steps, reports
        if expect_drift and head > stop + 200 and state == LETTERS.index("B"):
            assert max(tape) < head
            assert TABLE[state][0] == (1, 1, state)
            return None, reports
        previous = state
        w, delta, state = op
        if w:
            tape.add(head)
        else:
            tape.discard(head)
        head += delta
        steps += 1
    raise RuntimeError(("finite simulation budget exhausted", n, gaps))


def main():
    crosscheck()
    double = 0
    for n in [*range(4, 35), 38, 40, 44]:
        want = ordered(n)
        t4, seen4 = simulate(n, [4])
        t6, seen6 = simulate(n, [6])
        assert seen4 == seen6 == want
        assert t6 - t4 == 50 * len(want)
        double += t4 + t6
        if n in (4, 8, 10, 11, 24, 44):
            print("n", n, "T4", t4, "T6", t6, "observed reports", seen4)
    print("Two-clock checks, total moves", double)
    total = 0
    for n in (4, 5, 7, 8, 9, 10, 11):
        m = (n + 1) ** 2
        c = 2 * (m + 1)
        value = 4 * m**3 + 24 * m**2 + 50 * m + 54
        assert value % 3 == 0
        divisor = value // 3
        t, seen = simulate(n, [c])
        assert seen == ordered(n)
        assert t // divisor == len(seen)
        print("Single clock n", n, "c", c, "T", t, "divisor", divisor, "quotient", t // divisor)
        total += t
    print("One-clock checks, total moves", total)
    for n in (4, 10, 11, 16):
        for tail in ([2, 3, 5], [6, 2], [2, 3, 4, 7]):
            drift = bool(ordered(n)) and all(prime(x) for x in tail)
            ticks, seen = simulate(n, tail, drift)
            assert (ticks is None) == drift
            assert seen == (ordered(n)[:1] if drift else ordered(n))
    print("Mixed tails passed. All checks are finite.")


if __name__ == "__main__":
    main()
