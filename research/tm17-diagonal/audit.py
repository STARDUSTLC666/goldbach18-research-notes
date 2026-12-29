"""Finite, independent regression checks for the fixed Fork tables."""
from pathlib import Path
import re
from math import factorial

ROOT = Path(__file__).resolve().parent


def decode(k):
    spec = (ROOT/f'table{k}.txt').read_text().strip().split('_')
    assert len(spec) == k and all(len(s) == 6 for s in spec)
    lean = (ROOT/'src/ForkTables.lean').read_text().split(f'def table{k} : Machine {k}\n')[1]
    ops = re.findall(r'none|some \((?:true|false),(?:true|false),\d+\)', lean.split('\n\n')[0])
    assert len(ops) == 2*k

    def token(s):
        if s == 'none':
            return '---'
        b, d, j = s[6:-1].split(',')
        return str(int(b == 'true')) + ('R' if d == 'true' else 'L') + chr(65+int(j))

    assert ''.join(spec) == ''.join(map(token, ops))
    return {(chr(65+i), b): row[3*b:3*b+3] for i, row in enumerate(spec) for b in (0, 1)}


def prime(n):
    return n >= 2 and all(n % d for d in range(2, n))


def point(p, q):
    return 'B', p+1, {0, 1, *range(p+2, p+q+3)}


class Run:
    def __init__(self, tab, x):
        self.tab = tab
        self.s, self.h, self.w = x
        self.t = 0

    def now(self):
        return self.s, self.h, self.w

    def act(self):
        return self.tab[self.s, int(self.h in self.w)]

    def step(self):
        b, d, s = self.act()
        assert b != '-' and self.t < 3000000
        (self.w.add if b == '1' else self.w.discard)(self.h)
        self.s = s
        self.h += 1 if d == 'R' else -1
        self.t += 1

    def reach(self, p, q):
        pnt = point(p, q)
        while self.now() != pnt:
            self.step()
        return self.t


for k in (16, 17):
    table = decode(k)
    assert [key for key, op in table.items() if op == '---'] == ([] if k == 16 else [('Q', 1)])
    for i in range(k):
        r = Run(table, (chr(65+i), 0, set()))
        for _ in range(16):
            r.step()
        _, d, s = r.act()
        assert s == r.s and all((x < r.h if d == 'R' else x > r.h) for x in r.w)
    print(k, 'blank drift for all starts at step 16')
    count = 0
    for p in range(2, 18):
        for q in range(2, 18):
            ok = prime(p) and prime(q)
            if ok and q == 2:
                continue
            a = Run(table, point(p, q))
            a.reach(p+1, q+1 if ok else q-1)
            count += 1
    print(k, 'one-step input pairs checked', count)
    a = Run(table, point(3, 3))
    route = [(3, 3), (4, 4), (5, 3), (6, 4), (7, 3), (8, 4), (9, 3), (10, 2), (11, 1)]
    times = [a.reach(p, q) for p, q in route]
    assert times == [0, 127, 176, 401, 502, 913, 1098, 1477, 1786]
    print(k, 'start at 3+3', list(zip(route, times)))
    while a.t < 2824:
        a.step()
    if k == 17:
        assert a.act() == '---'
        print(k, 'halt after', a.t, 'transitions')
    else:
        old = (a.s, a.h, a.w.copy())
        a.step()
        a.step()
        assert old == a.now()
        print(k, 'two-step cycle')
    b = Run(table, point(2, 10))
    print(k, 'fresh 12 via 5+7', b.reach(5, 7), 'reaches 6+8', b.reach(6, 8))

for d in range(12):
    b = factorial(d+2)+2
    assert all((b+i) % (i+2) == 0 and i+2 < b+i and b-i >= 2 for i in range(d))
print('factorial witnesses checked for lengths 0 through 11')

# Compare the actual boundary behavior with the arithmetic classification.
for k in (16, 17):
    seeds = [(x, y) for x in range(2, 13) for y in range(1, 12)
             if (x+y) % 2 == 0 and x+y >= 6] + [(15, 1), (21, 1), (25, 1)]
    primes = 0
    depths = set()
    for left, right in seeds:
        p, q = left, right
        a = Run(decode(k), point(p, q))
        d = rises = 0
        while q != 1:
            ok = prime(p) and prime(q)
            d += 1
            rises += int(ok)
            assert d < 3*right and rises <= right
            p, q = p+1, q+(1 if ok else -1)
            a.reach(p, q)
        assert d+1 == right+2*rises and p == left+d
        if prime(p):
            primes += 1
            while a.s != 'B' or a.h != p+4 or a.h in a.w:
                a.step()
            z = a.s, a.h, a.w.copy()
            a.step()
            if k == 17:
                assert a.act() == '---'
            else:
                a.step()
                assert a.now() == z
        else:
            n = p+2
            while True:
                z = ('B', n+1, {0, 1})
                while a.now() != z:
                    a.step()
                if not prime(n):
                    break
                n += 2
            depth = (n-p-2)//2
            assert 0 <= depth <= 2
            depths.add(depth)
            a.step()
            while a.now() != z:
                a.step()
    assert depths == {0, 1, 2}
    print(k, 'classified', len(seeds), 'seeds, prime endpoints', primes, 'solo growth counts', sorted(depths))
