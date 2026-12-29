"""Independent bounded-interval audit using an explicit array of bits.
Exhausts all partial nine-worker tables with the thirteen displayed moves.
This script needs no Lean data and has no time or step cutoff.
"""
from collections import Counter
from itertools import product
from math import isqrt

WORKERS = "ABFGHILMK"
EXIT = "D"
core = dict(B0="0LM", B1="0RB", F0="0RF", F1="1LM", G0="0LG", G1="1LH",
            H0="0LH", H1="0LI", I1="1RL", L0="0RL", L1="1RF", M0="1LG", M1="1RB")
choices = ["".join(x) for x in product("01", "LR", WORKERS + EXIT)] + [None]
questions = [(3, "0"), (9, "1"), (5, "0")]
counts = Counter()
max_time = Counter()


def inspect(program, n, answer):
    cells = list("011" + "0" * n)
    head = len(cells) - 1
    state = "B"
    seen = set()
    while True:
        if not 0 <= head < len(cells):
            return "outside", len(seen)
        if state == EXIT:
            return ("ok" if cells[head] == answer else "wrong"), len(seen)
        key = state + cells[head]
        if key not in program:
            return key, len(seen)
        move = program[key]
        if move is None:
            return "undefined", len(seen)
        sig = state, head, tuple(cells)
        if sig in seen:
            return "cycle", len(seen)
        seen.add(sig)
        cells[head], direction, state = move
        head += 1 if direction == "R" else -1


def visit(program):
    for n, answer in questions:
        end, clock = inspect(program, n, answer)
        max_time[n] = max(max_time[n], clock)
        if end == "ok":
            continue
        if len(end) != 2:
            counts[n, end] += len(choices) ** (2 * len(WORKERS) - len(program))
            return
        for move in choices:
            visit({**program, end: move})
        return
    raise AssertionError(program)


if __name__ == "__main__":
    visit(core)
    assert sum(counts.values()) == 41 ** 5
    for n, _ in questions:
        for (k, reason), total in sorted(counts.items()):
            if n == k:
                print(f"First failure  n={n}  {reason:10}  {total}")
    print(f"Classified {sum(counts.values())} tables. No survivor.")
    print("Largest observed move counts", dict(max_time))
    ten = dict(core, A0="1RA", A1="1RK", I0="0RA", K0="1RN",
               K1="1RD", N0="0RN", N1="0RB")
    for n in range(2, 42):
        prime = all(n % j for j in range(2, isqrt(n) + 1))
        result, t = inspect(ten, n, "0" if prime else "1")
        assert result == "ok", (n, result, t)
    print("Positive control passed for 2 through 41. See ProbeUpper.upper for all n ≥ 2.")
