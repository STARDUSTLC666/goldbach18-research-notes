#!/usr/bin/env python3
"""Finite sanity checks on integer-coordinate configurations, separate from Lean."""
from pathlib import Path
import re
from math import isqrt

SYMBOLS = "CABDEFGHIKLMNOPQ"
TABLE = (
    "1LF1LG_0RK1RA_0LC1RB_0RB1LP_0RE0RP_1RF1LM_0LH0LG_1LI1LH_"
    "0RA0RL_0RN0RD_0RF1RL_0RB1LG_1RN1RB_---1RB_1LQ1RP_0LE0LO"
)


def check_table():
    src = (Path(__file__).resolve().parent / "src" / "EJCore.lean").read_text()
    table = {}
    pattern = r"\| (\w), (true|false) => some \((\w+),(\w+),(\w)\)"
    for state, bit, write, direction, target in re.findall(pattern, src):
        table[state, bit == "true"] = (
            ("1" if write == "true" else "0") +
            ("R" if direction == "true" else "L") + target
        )
    assert len(table) == 31 and "| O, false => none" in src
    assert "_".join(table.get((s, False), "---")+table[s, True] for s in SYMBOLS) == TABLE
    return {k: (op[0] == "1", 1 if op[1] == "R" else -1, op[2]) for k, op in table.items()}


PROGRAM = check_table()


def point(p, q, old):
    return (set(range(1-p, 0)) | set(range(1, q))
            | {-p-3-index for index, bit in enumerate(old) if bit})


def run(state, tape, target, limit=2_000_000):
    """Initial head at zero. At exit report transition count and displacement."""
    head = 0
    for time in range(limit+1):
        if (state == "B" and head not in tape and len(tape) == len(target)
                and {i-head for i in tape} == target):
            return time, head
        action = PROGRAM.get((state, head in tape))
        if action is None:
            raise AssertionError(("early halt", time, head))
        write, direction, state = action
        if write:
            tape.add(head)
        else:
            tape.discard(head)
        head += direction
    raise AssertionError(("missing target", limit))


def prime(k):
    return k >= 2 and all(k % i for i in range(2, isqrt(k)+1))


def first(p, q, old):
    a = max(i for i in range(3, p+1) if prime(i))
    b = p+q-a
    n = p+q+2 if prime(b) else b+1
    history = old if prime(b) else (1,)*(a-1)+(0,)+old
    t, dx = run("B", point(p, q, old), point(n-2, 2, history))
    return n, history, t, dx


def lap(n, length, width):
    start = n
    old = (1, 0, 1, 1)
    hist = old
    time = displacement = 0
    for i in range(length):
        assert n == start+2*i
        n, hist, t, dx = first(n-2, 2, hist)
        time += t
        displacement += dx
    assert n == start and hist == (1,)*width + (0,) + old
    print(f"lap {start} rows={length} steps={time} dx={displacement} extra_ones={width}")


if __name__ == "__main__":
    print(TABLE)
    t, x = run("C", set(), point(6, 2, ()))
    assert t == 173
    print(f"blank -> 8 steps={t} dx={x}")
    for a, b in ((89, 9), (3, 9), (4, 2), (8, 3), (96, 2), (101, 2), (110, 2)):
        n, hist, t, dx = first(a, b, (1, 0, 1))
        print(f"({a},{b}) -> {n} steps={t} dx={dx} history_added={len(hist)-3}")
    lap(5, 4, 6)
    lap(10, 45, 88)
    for n, wanted in ((98, 2), (308, 3), (488, 4), (992, 9), (2642, 11), (180596, 25)):
        failures = 0
        for a in range(n-2, 1, -1):
            if prime(a):
                if prime(n-a):
                    break
                failures += 1
        else:
            raise AssertionError(("no pair", n))
        assert failures == wanted
        print(f"row {n} unsuccessful_left_primes={failures} first_pair={a}+{n-a}")
