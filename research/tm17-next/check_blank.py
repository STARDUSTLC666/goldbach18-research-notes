"""Direct, finite, single-thread checks using absolute tape coordinates."""
from pathlib import Path
from itertools import combinations

rows = Path(__file__).with_name('table.txt').read_text().strip().split('_')
assert len(rows) == 17 and all(len(row) == 6 for row in rows)
program = {(q, b): row[b * 3:b * 3 + 3]
           for q, row in enumerate(rows) for b in (0, 1)}


class TM:
    def __init__(self, q, marks=(), table=program):
        self.q = q
        self.head = self.clock = 0
        self.ones = set(marks)
        self.table = table

    def slot(self):
        return self.q, int(self.head in self.ones)

    def move(self, steps=1):
        for _ in range(steps):
            a = self.table[self.slot()]
            if a is None:
                return False
            b, d, s = a
            (self.ones.add if b == '1' else self.ones.discard)(self.head)
            self.head += 1 if d == 'R' else -1
            self.q = ord(s) - 65
            self.clock += 1
        return True


def check_blank():
    all_used = set()
    total = 0
    for s in range(17):
        x = TM(s)
        used = {}
        lag, dest = [(0,0), (1,12), (3,11), (2,14), (2,0), (0,5),
                     (1,7), (0,7), (1,0), (0,9), (1,13), (0,11),
                     (1,1), (0,13), (0,14), (1,9), (2,9)][s]
        for t in range(257):
            used.setdefault(x.slot(), t)
            assert (x.slot()[1] == 1) == (s == 2 and t == 2)
            if t >= lag:
                n = t - lag
                target = 13-dest if s in (1,12) and n%2 else dest
                assert x.q == target
                want = set()
                if s in (0,4,5,8,10,13):
                    want = set(range(-n, 0))
                if s == 2:
                    want = {-n-1}
                if s == 6:
                    want = {n+1}
                if s in (3,14):
                    want = set(range(1, n+1+(s==3)))
                assert {p-x.head for p in x.ones} == want
            assert x.move()
        assert max(used.values()) <= 3
        all_used.update(used)
        for i in range(len(used)+1):
            for subset in combinations(used, i):
                table = program.copy()
                for k in subset:
                    table[k] = None
                for k in range(17):
                    if k != 8:
                        table[k, 1] = '0RA'
                u = TM(s, table=table)
                if subset:
                    assert not u.move(40)
                    assert u.clock == min(used[k] for k in subset)
                else:
                    assert u.move(40)
                total += 1
        print(chr(65+s), ' '.join(f'{chr(65+q)}{b}@{i}' for (q,b),i in used.items()))
    assert all_used == {(q,0) for q in range(17)} | {(8,1)}
    print(f'All blank starts: 18 slots, {total} altered runs checked')


def cost(p):
    test = 0
    for d in range(p-1, 0, -1):
        e, t = d-1, p-d-1
        sweep = sum(2*(i+1+e)+9 if i%d == e else
                    2*(i+1+(e-i%d-1))+7 for i in range(t))
        test += e+4+sweep
        if p%d == 0:
            test += t+4
            break
        test += e+t+4
    assert d > 1
    return test + p-(d-1)+2 + p+6


def check_seed(r):
    x = TM(14, [-r])
    for q in range(4):
        assert x.move(cost(r-q) + (2*r+5 if q == 0 else -1))
        assert x.slot() == (12,1)
        assert x.head == -1-q
        assert x.ones == {-r} | set(range(-r+2,-q)) | set(range(1-q,2))
    assert r != 27 or x.clock == 20622
    print(f'mark={-r} row={r-1} pair=({r-4},3) time={x.clock}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    check_blank()
    for r in (27,35,57,87):
        check_seed(r)
