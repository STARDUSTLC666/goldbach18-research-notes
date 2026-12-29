"""Cross-check the 9-state factor signal and alias classification on an absolute tape."""
from pathlib import Path
from itertools import combinations, product
from collections import Counter

ROOT = Path(__file__).parent
GATES = 'ABFGHIKLNMC'


def bare(x, z, w, r, v, u):
    rows = {}
    def pair(s, b, pos, neg):
        rows[s] = (neg, pos) if b else (pos, neg)
    pair("I", x, f"{z}RL", f"{1-x}RA")
    pair("L", r, f"{1-z}RL", f"{w}RF")
    pair("F", v, f"{1-w}RF", f"{u}LM")
    pair("M", w, None, f"{1-v}LG")
    pair("B", u, f"{1-w}RB", f"{1-u}LC")
    pair("C", w, None, f"{1-v}LG")
    pair("G", w, f"{1-r}LH", f"{v}LG")
    pair("H", z, f"{r}LI", f"{r}LH")
    pair("A", r, f"{x}RA", f"{z}RK")
    pair("K", v, f"{w}RN", None)
    pair("N", v, f"{1-w}RN", f"{1-w}RB")
    return rows


def quotient(rows, merges):
    # Enforce equality of successors until stable or an output conflict appears.
    groups = {a: a for a in GATES}
    stack = list(merges)
    while stack:
        a, b = stack.pop()
        right, left = groups[b], groups[a]
        if right == left:
            continue
        groups = {key: left if val == right else val for key, val in groups.items()}
        fixed = {}
        for s, row in rows.items():
            for j, act in enumerate(row):
                if act is None:
                    continue
                prior = fixed.setdefault((groups[s], j), act)
                if prior[:2] != act[:2]:
                    return None
                if groups[prior[2]] != groups[act[2]]:
                    stack.append((prior[2], act[2]))
    return { (s, j): a[:2] + groups[a[2]] for (s, j), a in fixed.items() }


def verify_families():
    counts = Counter()
    for c in product((0, 1), repeat=6):
        x, z, w, r, v, u = c
        rows = bare(*c)
        assert sum(bool(a) for row in rows.values() for a in row) == 19
        ids = {"".join(pair) for pair in combinations(GATES, 2) if quotient(rows, [pair])}
        assert ids == ({"KM", "KC", "MC"} if w == v else {"MC"})
        compact = quotient(rows, ["KM", "KC"])
        if compact is None:
            counts[10] += 1
            continue
        assert len(compact) == 18
        y = compact["K", w][2]
        valid = compact[y, u] == f"{1-w}RB"
        assert valid == (u != v)
        counts[9 if valid else 10] += 1
    assert counts == {9: 16, 10: 48}
    print("Delayed counter minima among the 64 color assignments:", sorted(counts.items()))


def audit(rows, n):
    tape = set(range(1 - n, 0))
    state = 'B'
    pos = 0
    prev = prev2 = None
    first = None
    gaps = []
    for t in range(1_000_000):
        if first is None and (prev2, prev, state) == ('A', 'K', 'G'):
            first = t - 2
            last = t - 1
        if first is not None and state == 'K':
            gaps.append(t - last)
            last = t
            if len(gaps) == 4:
                observed = (2*n + 6 - gaps[0]) // 2
                expected = max(k for k in range(1, n) if n % k == 0)
                assert observed == expected
                assert gaps == [2*(n - expected + k) + 6 for k in range(4)]
                return first, gaps, observed, t
        cmd = rows[state][int(pos in tape)]
        if cmd[0] == '1':
            tape.add(pos)
        else:
            tape.discard(pos)
        pos += 1 if cmd[1] == 'R' else -1
        prev2, prev, state = prev, state, cmd[2]
    raise AssertionError(f"No signal in test window for {n}")


def main():
    verify_families()
    rows = {s: (a, b) for s, a, b in
            (l.split() for l in (ROOT / 'table.txt').read_text().splitlines())}
    expected = quotient(bare(1, 0, 0, 1, 0, 1), ["KM", "KC"])
    assert { (s, j): row[j] for s, row in rows.items() for j in range(2)} == expected
    print("n first_A first_four_K_gaps largest_proper_divisor")
    total = 0
    for n in range(2, 90):
        first, gaps, divisor, steps = audit(rows, n)
        total += steps
        if n in (2, 3, 4, 7, 9, 25, 49, 77, 89):
            print(n, first, *gaps, divisor)
    print("Finite cross-check for 2..89 passed:", total, "defined moves")


if __name__ == "__main__":
    main()
