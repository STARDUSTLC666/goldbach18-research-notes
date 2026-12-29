"""Direct simulation from blank, no trial or proof-library dependencies."""
from collections import Counter
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
TABLE = dict(line.split() for line in (ROOT / 'tables.txt').read_text().splitlines())
RULE = re.compile(r'some \((true|false),(true|false),(\d+)\)|\bz\b')


def matches_source(name, value):
    source = (ROOT / 'src' / (name + '.lean')).read_text()
    rows = source.split('def table ', 1)[1].split('\n\n', 1)[0]
    rules = []
    for m in RULE.finditer('\n'.join(rows.splitlines()[1:])):
        a, b, c = m.groups()
        rules.append('---' if not c else
                     ('1' if a == 'true' else '0') +
                     ('R' if b == 'true' else 'L') + chr(int(c)+65))
    assert ''.join(rules) == value.replace('_', ''), name


def decode(value):
    return {chr(65+state)+str(bit): row[3*bit:3*bit+3]
            for state, row in enumerate(value.split('_')) for bit in (0, 1)}


def check(name, start, boot, first, increment, extra, offset, rows, hole='---'):
    transition = decode(TABLE[name].replace('---', hole))
    cells, reads = set(), Counter()
    t, head, state = 0, 0, start

    def advance(steps, trace=False):
        nonlocal t, head, state
        h0 = head
        obs = []
        for _ in range(steps):
            key = state + str(int(head in cells))
            if trace:
                obs.append((key, head-h0))
            reads[key] += 1
            write, move, state = transition[key]
            assert write != '-', (name, key, t)
            (cells.add if write == '1' else cells.discard)(head)
            head += 1 if move == 'R' else -1
            t += 1
        return obs

    advance(boot)
    ref, examples, count = {}, [], 0
    entry = 'P' if name == 'Counter17' else 'A'
    for row in range(rows):
        for column in range(row+1):
            p = first + increment*(row-column)
            q = first + increment*column
            split = head-offset
            expected = (set(range(split-p-extra, split)) |
                        set(range(split+1, split+q+extra+1)))
            assert (state, cells) == (entry, expected), (name, t, p, q)
            count += 1
            if row < 4:
                examples.append(f'{t}=({p},{q})')
            end = (column == row)
            if name == 'Counter17':
                steps = 6*q+48 if end else 5*p+33
            elif name == 'CounterWide':
                steps = q+15 if end else 4
            elif name == 'CounterSpare':
                steps = q+3 if end else 3
            else:
                steps = q+8 if end else 3
            tr = advance(steps, True)
            if not end:
                assert ref.setdefault(p, tr) == tr
            if name == 'Counter17':
                assert (tr[7][0] == 'F0') == end
                assert sum(k == 'Q0' for k, _ in tr) == int(end)
            elif name == 'Counter3':
                assert (tr[2][0] == 'C0') == end
            elif name == 'CounterWide' and end:
                assert tr[5][0] == 'B0'
    p, q = first + increment*rows, first
    split = head-offset
    assert state == entry and cells == (set(range(split-p-extra, split)) |
                                      set(range(split+1, split+q+extra+1)))
    if name == 'CounterSpare':
        assert not reads['C0']
    if hole == '---':
        print(name, 'start', start, 'accepted points', count, 'rows', rows,
              'next at', t, 'next pair', (p, q), 'used slots', len(reads))
        print(' '.join(examples))
    return t, state, head, cells, reads


for key, value in TABLE.items():
    matches_source(key, value)
print('All four tables agree with source.')
check('Counter3', 'A', 6, 1, 1, 0, 0, 100)
check('CounterWide', 'C', 13, 1, 2, 1, 0, 100)
check('Counter17', 'G', 9, 1, 2, 1, -1, 80)
args = ('CounterSpare', 'A', 0, 0, 1, 0, 0, 100)
baseline = check(*args)
for write in '01':
    for move in 'LR':
        for to in 'ABC':
            assert check(*args, write+move+to) == baseline
print('CounterSpare matches for all 13 C0 choices.')
