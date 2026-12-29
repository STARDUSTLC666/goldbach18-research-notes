"""Local finite regression checks, independent of the proofs."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
U, V, W = '110', '111100110', '1111000110'


def decode(source, path, n):
    table = (ROOT/path).read_text().strip()
    rows = table.split('_')
    assert len(rows) == n and all(len(row) == 6 for row in rows)
    text = (ROOT/'src'/source).read_text()
    table_def = text.split(f' : Machine {n}\n', 1)[1].split('\n\n', 1)[0]
    ops = re.findall(r'none|some \((?:true|false),(?:true|false),\d+\)', table_def)
    assert len(ops) == 2*n

    def encode(op):
        if op == 'none':
            return '---'
        b, d, q = op[6:-1].split(',')
        return str(int(b == 'true')) + ('R' if d == 'true' else 'L') + chr(65+int(q))

    assert ''.join(map(encode, ops)) == ''.join(rows)
    return {(chr(65+i), b): row[b*3:b*3+3] for i, row in enumerate(rows) for b in (0, 1)}


short = decode('RibbonBase.lean', 'table.txt', 14)
auto = decode('RibbonAuto.lean', 'auto16.txt', 16)
assert [k for k, v in short.items() if v == '---'] == [('C', 0)]
assert [k for k, v in auto.items() if v == '---'] == [('O', 1)]


def prime(n):
    return n >= 2 and all(n % d for d in range(2, n))


def frame(n):
    word = ''.join((W if q == 2 else V) + '1'*(n-q-1)+'0'+U+'1'*(q-1)+'0'
                   for q in range(2, n-1))
    assert len(word) == (n-3)*(n+12)+1
    return word


class Run:
    def __init__(self, machine, text=''):
        self.machine = machine
        self.tape = {i for i, b in enumerate(text) if b == '1'}
        self.x = self.t = 0
        self.s = 'C' if machine == short else 'A'

    def action(self):
        return self.machine[self.s, int(self.x in self.tape)]

    def step(self):
        b, d, s = self.action()
        assert b in '01' and self.t < 10_000_000
        (self.tape.add if b == '1' else self.tape.discard)(self.x)
        self.x += 1 if d == 'R' else -1
        self.s = s
        self.t += 1


def check(machine, xs):
    before = '' if machine == short else '000'
    text = before + ''.join(map(frame, xs)) + W
    run = Run(machine, text)
    b = len(before)
    for n in xs:
        b += len(frame(n))
        while run.x < b:
            run.step()
        good = any(prime(p) and prime(n-p) for p in range(2, n-1))
        assert run.s in ('CD' if good else 'J')
        if not good:
            while run.action() != '---':
                run.step()
            assert run.x == b + (6 if machine == short else 7)
            print(len(machine)//2, xs, 'rejected', n, 'time', run.t, 'cell', run.x)
            return run.t
    while run.x < len(text):
        run.step()
    assert run.s == 'N'
    for k in range(12):
        run.step()
        assert run.s == 'N' and run.x == len(text)+k+1
    print(len(machine)//2, xs, 'drift', run.t-12, 'cell', run.x-12)


def blank():
    r = Run(auto)
    n = 3
    values, clocks = [], []
    while n < 57:
        while not (r.s == 'B' and r.tape == {0, 1} and r.x == n+1):
            r.step()
        values.append(n)
        clocks.append(r.t)
        while r.s != 'D':
            r.step()
        a = max(d for d in range(1, n) if n % d == 0)-1
        assert r.x == n-a+1 and r.tape == set(range(n+1))
        r.step()
        n += 2 if prime(n) else 4
    assert values[:7] == [3, 5, 7, 9, 13, 15, 19]
    assert clocks[:7] == [16, 64, 210, 542, 930, 2604, 3968]
    print('blank trial numbers', values)
    print('blank trial clocks', clocks)


for machine, expected in [(short, 2087), (auto, 2091)]:
    assert check(machine, [4, 6, 11, 8]) == expected
    check(machine, [])
    check(machine, [11])
    check(machine, list(range(4, 41, 2)))
blank()
