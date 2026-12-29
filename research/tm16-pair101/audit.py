"""Finite checks in absolute coordinates. The universal results are in src/."""
from math import isqrt
from pathlib import Path

here = Path(__file__).resolve().parent
table = (here / 'table0.txt').read_text().strip().split('_')
assert len(table) == 16 and all(len(row) == 6 for row in table)
actions = [row[j:j+3] for row in table for j in (0, 3)]
assert [i for i, a in enumerate(actions) if a == '---'] == [26]
moves = [None if a == '---' else (int(a[0]), 1 if a[1]=='R' else -1,
                                  ord(a[2])-65) for a in actions]
assert all(a is None or 0 <= a[2] < 16 for a in moves)
assert moves[0] == (1,1,0)
def run(marks):
    tape = set(marks)
    s = head = 0
    for time in range(2_000_000):
        if s == 0 and all(i < head for i in tape):
            return False, time, head, tape
        cmd = moves[2*s + int(head in tape)]
        if cmd is None:
            return True, time, head, tape
        bit, delta, s = cmd
        (tape.add if bit else tape.discard)(head)
        head += delta
    raise AssertionError(marks)
def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n)+1))
def pairs(n):
    return [(p,n-p) for p in range(2,n-1) if prime(p) and prime(n-p)]
def double(n):
    return {n-4,n-2}
def check():
    for n in range(5,43):
        ps = pairs(n)
        ok, steps, h, tape = run(double(n))
        assert ok == (not ps) and (not ok or n <= steps+3)
        if ps:
            p,q = max(ps)
            assert h == n
            assert tape == set(range(h-q-2,h-3)) | set(range(h-q-2-p,h-q-3))
        ok, steps, _, _ = run({n-3})
        assert ok == (not ps and not prime(n-1)) and (not ok or n <= steps+2)
    print('One and two markers, n=5..42. Checked maximal first prime on success.')
    assert run(double(6) | {8,10})[:2] == (True,183)
    print('Two frames for 6, no gap, halt after 183 steps.')
    tried = 0
    for n in range(6,19,2):
        for m in range(6,22):
            for g in range(9):
                marks = double(n) | {n+g+i for i in double(m)}
                assert run(marks)[0] == (not pairs(n) or not prime(m-2+g))
                tried += 1
    print('Checked the two-frame criterion in',tried,'cases.')
    assert 3+11 == 14 and 5+11 == 16
    print('Consecutive counterexample with p=11 for gaps 0..2')
    for g in range(3):
        ok,t,_,_ = run(double(14) | {14+g+i for i in double(16)})
        assert ok
        print('gap',g,'first trial',14+g,'halt',t)
if __name__ == '__main__':
    check()
