#!/usr/bin/env python3
"""Finite sanity checks on integer-coordinate configurations, separate from Lean."""
from pathlib import Path
import re
from itertools import product
from random import Random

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


def plus(cost, answer):
    return None if answer is None else cost+answer


def rewind(left, right):
    """Direct pattern formula. No step-by-step movement within the gap."""
    n = len(left) - len(left.lstrip("1"))
    return plus(3*n+3, bead(n*"1" + right))


def bead(word):
    first = word.find("1")
    if first == -1:
        return None
    second = word.find("1", first+1)
    if second == -1 or word[second+1:second+2] == "1":
        return None
    return first+5*(second-first-1)+4


def predict(s, left, right):
    """Left starts at -1 and right at 0. Truncate the entire left word."""
    left = left[:3]
    a = (left+"0")[0]
    b = (right+"0")[0]
    l, r = left[1:], right[1:]
    if s == "O":
        return None if b == "1" else 0
    if s == "Q":
        if b == "1":
            return None if a == "1" else 1
        return rewind(left, r)
    if s == "P":
        if b == "1":
            return None if a == "1" or r.startswith("1") else 3
        return plus(1, predict("Q", l, a+"1"+r))
    if s == "E":
        return plus(1, predict("P", "0"+left, r) if b == "1" else bead(r))
    if s == "D":
        return plus(1, predict("P", l, a+"1"+r)) if b == "1" else None
    if s == "K":
        return plus(1, predict("D", "0"+left, r)) if b == "1" else None
    if s == "A":
        return None if b == "1" else plus(1, predict("K", "0"+left, r))
    if s == "I":
        return None if b == "1" else plus(1, predict("A", "0"+left, r))
    if s not in "BCFGHLMN":
        raise AssertionError(("unknown state", s))
    return None


def raw(s, left, right, limit):
    """Use the original untruncated tape and the raw instruction table."""
    tape = {-1-i for i, c in enumerate(left) if c == "1"}
    tape.update(i for i, c in enumerate(right) if c == "1")
    head = 0
    for time in range(limit+1):
        op = PROGRAM.get((s, head in tape))
        if op is None:
            return time
        write, direction, s = op
        if write:
            tape.add(head)
        else:
            tape.discard(head)
        head += direction
    return None


def test(s, l, r):
    t = predict(s, l, r)
    limit = max(13, 5*len(r))
    assert t is None or t <= limit
    observed = raw(s, l, r, limit+8)
    if t != observed:
        raise AssertionError((s, l, r, t, observed))
    return t


def words(n):
    return ["".join(w) for w in product("01", repeat=n)]


if __name__ == "__main__":
    print(TABLE)
    count = 0
    for s in SYMBOLS:
        values = []
        for l in words(5):
            for r in words(7):
                t = test(s, l, r)
                count += 1
                if t is not None:
                    values.append(t)
        print(f"{s}: halts={len(values)} max={max(values, default=None)}")
    print(f"Exhaustive 5+7 bit tests: {count}.")
    rng = Random(103)
    for _ in range(3000):
        s = rng.choice(SYMBOLS)
        l = "".join(rng.choices("01", k=rng.randrange(0, 62)))
        r = "".join(rng.choices("01", k=rng.randrange(0, 62)))
        test(s, l, r)
    print("Random inputs: 3000, deterministic seed 103.")
    for n in range(301):
        l, r = ("11", "0"*n) if n < 3 else ("1", "0"*(n-1)+"1")
        assert test("Q", l, r) == max(13, 5*n)
    print("Sharpness witnesses: every R=0..300.")
    assert test("Q", "11", "") == 13
    assert test("Q", "111", "") is None
    print("Three bits on the left are necessary. No discrepancies.")
