"""One-row checks, using absolute positions and a finite set of marked cells."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent


def decode(g):
    text = (ROOT/f'table{g}.txt').read_text().strip().split('_')
    assert len(text) == 17 and all(len(row) == 6 for row in text)
    src = (ROOT/'src/ReverseCore.lean').read_text().split(f'def table{g} : Machine 17\n')[1]
    cells = re.findall(r'none|some \((?:true|false),(?:true|false),\d+\)', src.split('\n\n')[0])
    assert len(cells) == 34

    def encode(s):
        if s == 'none':
            return '---'
        b, d, v = s[6:-1].split(',')
        return str(int(b == 'true')) + ('R' if d == 'true' else 'L') + chr(65+int(v))

    assert ''.join(map(encode, cells)) == ''.join(text)
    table = {(chr(65+i), b): row[3*b:3*b+3] for i, row in enumerate(text) for b in (0, 1)}
    assert [k for k, v in table.items() if v == '---'] == [('C', 0)]
    return table


def prime(n):
    return n >= 2 and all(n % k for k in range(2, n))


def point(n, p):
    lo = 2-n
    return 'P', lo-1, set(range(lo, 5)) - {lo+p+1}


def walk(tab, n, sparse=False):
    s, h, marks = ('F', 0, {2-n, 1, 3, 4}) if sparse else point(n, n-2)
    t = 0
    checks = []
    answers = [p for p in range(n-2, 1, -1) if prime(p) and prime(n-p)]
    while True:
        if sparse and t == 3*n+5:
            assert (s, h, marks) == point(n, n-2)
        if s == 'P' and h not in marks:
            p = n-2-len(checks)
            assert (s, h, marks) == point(n, p)
            checks.append(p)
        if s == 'A' and h == 7:
            assert answers and checks[-1] == max(answers)
            assert marks == point(n, checks[-1])[2]
            return t, checks
        cmd = tab[s, int(h in marks)]
        if cmd == '---':
            assert not answers and checks[-1] == 1
            assert s == 'C' and h == -n-1
            assert marks == set(range(1-n, 5))
            return t, checks
        bit, direction, s = cmd
        (marks.add if bit == '1' else marks.discard)(h)
        h += 1 if direction == 'R' else -1
        t += 1
        assert t < 10000000


m0, m1 = decode(0), decode(1)
for n in range(4, 36):
    t, pairs = walk(m0, n)
    assert walk(m1, n) == (t, pairs)
    total, more = walk(m1, n, True)
    assert more == pairs and total == 3*n+5+t
    if n in (4, 6, 11, 12, 17, 25):
        print('n', n, 'seed to row', 3*n+5, 'total', total, 'left values', pairs)
assert walk(m1, 11, True)[0] == 2026
print('Both tables and four-mark launch agree for all n from 4 through 35.')
