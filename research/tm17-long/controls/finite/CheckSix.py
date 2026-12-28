"""Replay all eleven probes and the 89+9 obstruction for all survivors.
Each controller relabeling class also receives a full sparse-tape replay.
This checks the output of NeighborSix.cc, not the completeness of its search.
"""
from pathlib import Path
from sys import argv
from Long17 import ACTIONS, pair, hit, rt, right, carry
from OrbitSix import orbit


def probes():
    for p, q in ((3, 3), (5, 7)):
        yield 'D', hit(p, 1, q), rt(p, q), q+9
    for p, q, d in ((4, 2, 2), (6, 2, 3), (9, 3, 3), (10, 2, 5), (25, 5, 5)):
        yield 'D', hit(p, d, q), pair(p-1, q+1), 5*(d-2)+2*p+16
    for p, q in ((3, 3), (5, 7), (2, 2)):
        yield 'D', right(p, q, 1), pair(p+q, 2), 2*(p+q)+19
    yield 'A', (), pair(2, 2), 82


def first(m, s, start, goal, bound):
    cells = set(start)
    h = 0
    for i in range(1, bound+1):
        action = m[s+str(int(h in cells))]
        assert action != '---'
        w, d, s = action
        (cells.add if w == '1' else cells.discard)(h)
        h += 1 if d == 'R' else -1
        if s == 'B' and h not in cells:
            rel = {pos-h for pos in cells}
            if goal is None or rel == goal:
                return i, h, rel
    raise AssertionError((s, start, goal, bound))


def blank(m, steps):
    action = {}
    for key, a in m.items():
        if a != '---':
            action[key[0], int(key[1])] = (a[0] == '1', 1 if a[1] == 'R' else -1, a[2])
    cells = set()
    h, s = 0, 'A'
    for _ in range(steps):
        w, d, s = action[s, h in cells]  # an earlier undefined action raises
        (cells.add if w else cells.discard)(h)
        h += d
    assert (h, s, h in cells) == (103, 'E', True)
    assert (s, True) not in action


def verify(path):
    rows = path.read_text().splitlines()
    assert len(rows) == 26
    classes = {}
    for line in rows:
        before, t = line.split('after ')
        steps, *end = t.split()
        assert end == ['steps', 'at', '103']
        steps = int(steps)
        m = ACTIONS | dict(x.split('=') for x in before.split())
        for args in probes():
            first(m, *args)
        k, h, rel = first(m, 'D', right(89, 9, 3), None, 250)
        assert rel == carry(89, 9) and h == -9
        key = min(orbit(m))
        if key not in classes:
            blank(m, steps)
            classes[key] = (steps, k)
        assert classes[key] == (steps, k)
    assert len(classes) == 6
    print('bounded probes checked', len(rows)*len(list(probes())))
    print('89+9 first B0 has stray 01 in all', len(rows), 'cases')
    print('blank E1 time and first B0 delay after D1')
    for item in sorted(classes.values()):
        print(*item)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    verify(Path(argv[1]) if len(argv) > 1 else Path(__file__).with_name('expected') / 'neighborSix.log')
