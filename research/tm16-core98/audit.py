"""Finite absolute-coordinate checks of the short machine."""
from pathlib import Path
import re

NAMES = 'ABDEFGHIKLMNOPQX'


def parse_table():
    src = (Path(__file__).parent / "src" / "PivotPath16.lean").read_text()
    part = src.split('def program :', 1)[1].split('def marks', 1)[0]
    rows = {}
    def action(t):
        if t == 'none':
            return None
        b, right, j = t[6:-1].split(',')
        return int(b == 'true'), 1 if right == 'true' else -1, NAMES[int(j)]

    for ix, y, n in re.findall(r'\| (\d+|_) => if b then (.+) else (.+)', part):
        name = NAMES[int(ix)] if ix != '_' else 'X'
        rows[name] = action(n), action(y)
    assert len(rows) == 16
    assert [(s, b) for s, row in rows.items() for b, a in enumerate(row) if a is None] == [('O', 0)]
    return rows


def ones(p, q):
    return set(range(-p+1, 0)) | set(range(1, q))


def check(rows, p, q, kind):
    tape = ones(p, q)
    state, head = 'B', 0
    if kind == 'left':
        target = ones(p-1, q+1)
        end = 'B'
    elif kind == 'both':
        target = set(range(-q-2, -3)) | set(range(-p-q-2, -q-3))
        end = 'X'
    else:
        target = ones(q-2, 3) | set(range(-q-p+1, -q))
        end = 'B'
    for step in range(2_000_000):
        if step and state == end and len(tape) == len(target) and {x-head for x in tape} == target:
            print(kind, p, q, step, 'steps', 'head', head)
            return
        write, shift, state = rows[state][int(head in tape)]
        (tape.add if write else tape.discard)(head)
        head += shift
    raise AssertionError((p, q, kind, target))


def main():
    rows = parse_table()
    for a in [(4, 2), (6, 2), (25, 3), (49, 9)]:
        check(rows, *a, 'left')
    for a in [(3, 3), (5, 7), (13, 11)]:
        check(rows, *a, 'both')
    for a in [(3, 9), (5, 15), (89, 9)]:
        check(rows, *a, 'right')


if __name__ == "__main__":
    main()
