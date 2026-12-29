"""Absolute-coordinate cross-check for the hidden-state theorem, Python 3.
No solver packages required. The Lean proof uses none of this program.
"""
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
NAMES = "ABCDEFGHIJKLMNOPQ"
SLICES = [(0, 0, 115), (1, 0, 76), (1, 182, 17),
          (1, 260, 20), (1, 353, 27), (2, 0, 67)]


def table():
    rows = (ROOT / "table.txt").read_text().strip().split("_")
    assert len(rows) == 17 and all(len(row) == 6 for row in rows)
    return {(name, b): row[3*b:3*b+3]
            for name, row in zip(NAMES, rows) for b in range(2)}


def simulate(machine):
    # All three snapshots lie in one uninterrupted run.
    # The first two have respective heads at the left-prime D0 exits.
    patterns = [("D", set(range(-p-1, 0)) | set(range(1, 1+q+1)))
                for p, q in [(23, 3), (89, 9)]]
    patterns.append(("A", set(range(-5, 0)) | set(range(8, 22)) | {23}))
    counts = [max(i+n for k, i, n in SLICES if k == j) for j in range(3)]
    starts = [None] * 3
    tape = {-27}
    s, h = "O", 0
    runs = [[], [], []]
    # The third snapshot must be inside the initial boot phase, and
    # specifically 3617 steps after the first (26, 0) point.
    boot = None
    point = {-26} | set(range(-24, 1)) | {2}
    for t in range(12_000_000):
        b = int(h in tape)
        write, direction, dest = machine[s, b]
        if boot is None and s == "M" and {i-h for i in tape} == point:
            boot = t
        if s == "D" and not b:
            view = {i-h for i in tape}
            for j in (0, 1):
                if starts[j] is None and patterns[j] == (s, view):
                    starts[j] = t
        if boot is not None and t == boot + 3617:
            assert patterns[2] == (s, {i-h for i in tape})
            starts[2] = t
        if starts[1] is not None or t < 60_000:
            for j, start in enumerate(starts):
                if start is not None and t < start + counts[j]:
                    action = 4*b + 2*int(write) + int(direction == "R")
                    runs[j].append((s, action))
        if starts[1] is not None and t+1 == starts[1]+counts[1]:
            break
        if write == "1":
            tape.add(h)
        else:
            tape.discard(h)
        s = dest
        h += 1 if direction == "R" else -1
    assert all(len(x) == n for x, n in zip(runs, counts))
    print("Observed (26,0) at", boot, "and three window origins at", *starts)
    record = []
    for k, i, n in SLICES:
        record.extend(runs[k][i:i+n])
        record.append(("-", 8))
        print("Window", k, "start", starts[k]+i, "actions", n)
    src = (ROOT / "src/OrbitWord.lean").read_text()
    packed = int(re.search(r"0x[0-9a-f]+", src).group(0), 16)
    assert packed == sum(v << (4*i) for i, (_, v) in enumerate(record))
    assert len(record) == 328 and sum(v != 8 for _, v in record) == 322
    print("All 322 read/write/direction triples match OrbitWord.lean")
    return [v for _, v in record]


def solve(w, machine):
    # Only input, output and direction are used. Unknowns are one hidden
    # state per index. The target's state at a separator is unconstrained
    # except for the destination of the preceding move.
    slots = [[i for i, g in enumerate(w) if g == a] for a in range(8)]
    src = (ROOT / "src/OrbitAnchor.lean").read_text()
    anchors = [tuple(map(int, x.split(","))) for x in
               re.findall(r"theorem cl\d : Clique q \[([\d,]+)\]", src)]
    assert [len(a) for a in anchors] == [4, 5, 3, 3, 3, 2, 4, 6]

    # Each component stores a representative observation for each read bit.
    # Blocks are explicitly merged. There is no assumed predecessor map.
    def start():
        reps = list(range(len(w)))
        comp = [(i,) for i in reps]
        seen = [(i if g < 4 else -1, i if 4 <= g < 8 else -1)
                for i, g in enumerate(w)]
        return reps, comp, seen

    def incompatible(ctx, x, y):
        reps, _, seen = ctx
        pending = [(reps[x], reps[y])]
        done = set()
        while pending:
            a, b = pending.pop()
            if a == b or (a, b) in done:
                continue
            done.add((a, b))
            for i, j in zip(seen[a], seen[b]):
                if i < 0 or j < 0:
                    continue
                if w[i] != w[j]:
                    return True
                pending.append((reps[i+1], reps[j+1]))
        return False

    def merge(ctx, x, y):
        reps, comp, seen = ctx
        pending = [(x, y)]
        while pending:
            x, y = pending.pop()
            a, b = reps[x], reps[y]
            if a == b:
                continue
            if len(comp[a]) < len(comp[b]):
                a, b = b, a
            for i, j in zip(seen[a], seen[b]):
                if i >= 0 and j >= 0:
                    if w[i] != w[j]:
                        return False
                    pending.append((i+1, j+1))
            seen[a] = tuple(j if i < 0 else i for i, j in zip(seen[a], seen[b]))
            comp[a] += comp[b]
            for t in comp[b]:
                reps[t] = a
        return True

    initial = start()
    for group, items in enumerate(anchors):
        assert all(w[i] == group for i in items)
        assert all(incompatible(initial, i, j) for i, j in combinations(items, 2))

    # Read the canonical naming only when reporting a solution.
    src = (ROOT / "src/OrbitLabel.lean").read_text()
    names = {NAMES[int(i)]: int(p) for i, p in
             re.findall(r"\| (\d+), false => (\d+)", src)}
    names["Q"] = int(re.search(r"\| _, false => (\d+)", src).group(1))
    accepted = set()
    distributions = set()

    def inspect(ctx, bounds):
        reps = ctx[0]
        labels = {reps[p]: name for name, p in names.items()}
        assert len(labels) == 17
        found = {}
        for i, g in enumerate(w):
            if g == 8:
                continue
            key = (labels[reps[i]], g // 4)
            item = str((g//2) % 2) + ("R" if g % 2 else "L") + labels[reps[i+1]]
            assert found.setdefault(key, item) == item
        assert len(found) == 34
        distributions.add(bounds)
        accepted.add(tuple((k+str(b), a) for (k, b), a in sorted(found.items())
                           if machine[k, b] != a))

    def explore(ctx, basis, bounds):
        reps = ctx[0]
        while True:
            best = None
            for g, items in enumerate(slots):
                old = {reps[i] for i in basis[g]}
                if len(old) < len(basis[g]):
                    return
                extra = len(old) < bounds[g]
                for i in items:
                    if reps[i] in old:
                        continue
                    old.add(reps[i])
                    options = [j for j in basis[g] if not incompatible(ctx, i, j)]
                    n = len(options) + extra
                    if not n:
                        return
                    if best is None or n < best[0]:
                        best = (n, g, i, options, extra)
                        if n == 1:
                            break
                if best is not None and best[0] == 1:
                    break
            if best is None:
                inspect(ctx, bounds)
                return
            n, g, i, options, extra = best
            if n == 1:
                if extra:
                    basis[g] += (i,)
                elif not merge(ctx, i, options[0]):
                    return
                continue
            for j in options:
                copy = tuple(x.copy() for x in ctx)
                if merge(copy, i, j):
                    explore(copy, basis.copy(), bounds)
            if extra:
                basis[g] += (i,)
                explore(ctx, basis, bounds)
            return

    pairs = list(combinations_with_replacement(range(4), 2))
    for a, b in product(pairs, repeat=2):
        cap = tuple(len(anchors[i]) + (a if i < 4 else b).count(i % 4)
                    for i in range(8))
        explore(start(), anchors.copy(), cap)
    assert distributions == {(4, 7, 3, 3, 3, 2, 5, 7)}
    p, q = ("M0", "0RN"), ("Q0", "0LD")
    assert accepted == {(), (p,), (q,), (p, q)}
    print("100 pairs of capacity bounds tested")
    print("Only distribution", *next(iter(distributions)))
    print("Consistent changes", sorted(accepted))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable checks")
    original = table()
    solve(simulate(original), original)
