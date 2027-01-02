"""Finite regression for Tick16. Execute raw TM moves on absolute coordinates.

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


def cap(n):
    if n == 4:
        return 1
    if n % 2:
        return 2
    return 1 + (n-2)//6 + (n-4)//6


def verify(rows, *, compact=False):
    assert rows and (not compact or len(rows) == 1)
    tape = {-1}
    base = 0
    for n, k in rows:
        assert n >= 4 and k >= 0
        tape.update((base, base+n+1, base+n+4))
        for j in range(k):
            tape.update((base+n+7+5*j, base+n+9+5*j))
        base += n + 5 + 5*k
    if compact and rows[0][1]:
        tape.remove(base-1)
    assert len(tape) == 1 + sum(3 + 2*k for _, k in rows) - int(compact and rows[0][1]>0)
    end = base
    expected = tape.copy()
    head = steps = base = 0
    state = START
    for n, k in rows:
        pairs = ordered(n)
        size = len(pairs)
        assert size <= cap(n)
        assert (size > 1) == any(p != q for p, q in pairs)
        accepted = k < size
        expected.remove(base + n + 1)
        expected.add(base + (pairs[k][0] + 2 if accepted else 3))
        for j in range(min(k, size)):
            expected.remove(base+n+7+5*j)
        next_row = base + n + 5 + 5*k
        while steps < 5_000_000:
            op = TABLE[state][head in tape]
            if op is None:
                assert not accepted and (state, head) == (STOP, base+2)
                assert tape == expected
                assert sum(head+n+5+5*j not in tape for j in range(k)) == size
                return steps
            previous = state
            ink, move, state = op
            if ink:
                tape.add(head)
            else:
                tape.discard(head)
            head += move
            steps += 1
            if state == START and previous == LETTERS.index('D') and head == next_row:
                assert accepted and tape == expected
                base = next_row
                break
            if head > end + 20:
                assert compact and accepted and state == LETTERS.index("B")
                assert max(tape) < head and TABLE[state][0] == (1, 1, state)
                return None
        else:
            raise RuntimeError(("budget exhausted", rows))
    assert base == end and state == START and max(tape) < head
    for _ in range(64):
        ink, move, state = TABLE[state][head in tape]
        if ink:
            tape.add(head)
        else:
            tape.discard(head)
        head += move
    assert state == LETTERS.index("B") and max(tape) < head
    assert TABLE[state][0] == (1, 1, state)
    return None


def main():
    crosscheck()
    checks = 0
    for n in range(4, 31):
        size = len(ordered(n))
        times = set()
        for k in sorted(set(range(size+3)) | {cap(n)}):
            for compact in (False, True):
                t = verify([(n,k)], compact=compact)
                assert (t is None) == (k < size)
                if t is not None:
                    times.add(t)
                checks += 1
        assert len(times) == 1
        print(f"n={n:2d} R={size} cap={cap(n)} T={times.pop()}")
    print(f"{checks} single-row runs, ordinary and compact")
    successes = [(n,k) for n in range(4, 24) for k in range(len(ordered(n)))]
    assert verify(successes) is None
    print(f"{len(successes)} consecutive accepted rows, then right drift")
    for n in range(4, 24):
        k = len(ordered(n))
        t = verify(successes+[(n,k+1),(11,0),(10,2)])
        assert t >= 14*len(successes)+n+11
    print("20 mixed queues, first failed row, preserved history and untouched suffix")
    for n in range(4, 25):
        t = verify([(n,k) for k in range(cap(n)+1)])
        assert t >= 14*len(ordered(n))+n+11
        if n in (10,11,20):
            print(f"ledger n={n} T={t} rows saved={ordered(n)}")
    print("21 finite ledgers checked")
    print("Finite regressions only")

if __name__ == "__main__":
    main()
