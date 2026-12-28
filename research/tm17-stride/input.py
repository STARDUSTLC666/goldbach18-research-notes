"""Absolute-coordinate cross-checks. The finite tests are not proof inputs."""
from math import isqrt
from pathlib import Path

if not __debug__:
    raise RuntimeError('Run with assertions enabled')

spec = '1RK1RA_0LE0RB_1LQ0RC_0RO1LP_0LG---_1LM0RF_1LG0LH_1LH1LI_0RA1RL_???1RQ_1RD1RN_1RF0RL_0LG1RB_0RB0RN_0RJ1RM_0LD1LP_1LB1RC'

def move(code):
    if code in ('---', '???'):
        return None
    return int(code[0]), (1 if code[1] == 'R' else -1), ord(code[2])-65

def action(code):
    if code == '???':
        return 'o'
    if code == '---':
        return 'none'
    w, d, q = move(code)
    return f"some ({str(bool(w)).lower()},{str(d==1).lower()},{q})"

rows = spec.split('_')
board = {(s, b): move(row[3*b:3*b+3]) for s, row in enumerate(rows) for b in range(2)}
lines = [f"  | {s if s<16 else '_'} => ({action(r[:3])},{action(r[3:])})"
         for s, r in enumerate(rows)]
assert '\n'.join(lines) in (Path(__file__).parent/'src/StrideTrial.lean').read_text()
dual = dict(board)
dual[2, 0] = move('1LB')
dual[16, 0] = None
print('Verified all 34 instruction slots against StrideTrial.lean')

def machine(table, start, cells, limit):
    tape = set(cells)
    h, s = 0, start
    for t in range(limit + 1):
        yield t, h, s, tape
        m = table[s, h in tape]
        if m is None:
            return
        w, d, s = m
        (tape.add if w else tape.discard)(h)
        h += d

def prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n) + 1))

def signal(p, q):
    return set(range(-q-3, -2)) | set(range(-p-q-5, -q-4))

def pair(p, q):
    return {-p, -p-1} | set(range(1, q+2))

def rel(h, tape):
    return {i-h for i in tape}

def check_line(table, p, q):
    n = p + q
    win = next((j for j in range(q, n) if prime(j) and prime(n-j)), None)
    for t, h, s, tape in machine(table, 1, pair(p, q), 8_000_000):
        if table[s, h in tape] is None:
            break
    if win is None:
        assert s == 4 and h in tape
        assert rel(h, tape) == {-1, 0} | set(range(2, n+2))
    else:
        assert s == 9 and h not in tape
        assert rel(h, tape) == signal(n-win, win)
    return t

def compare(p, q):
    a, b = check_line(board, p, q), check_line(dual, p, q)
    if p >= 3 and not (prime(p) and prime(q)):
        assert b-a >= p+3
    else:
        assert a == b
    return a, b, b-a

for p in range(1, 22, 2):
    for q in range(3, 24, 2):
        compare(p, q)
print('Checked 121 odd inputs against the least permitted pair or E1')
for p, q in ((89, 9), (95, 3)):
    print(f'({p},{q}) Stride17 / Dual17 / saved:', *compare(p, q))

# Test all standard odd inputs as blank-start targets. The right block has
# q+1 bits and the left block has just two bits. No bound is imposed on p.
def odd_input(h, s, tape):
    if s != 1 or h in tape or h+1 not in tape or len(tape) < 6 or len(tape) % 2:
        return False
    p, q = h-min(tape)-1, len(tape)-3
    return p >= 3 and p % 2 == 1 and rel(h, tape) == pair(p, q)

choices = [None] + [(w, d, s) for w in (0, 1) for d in (-1, 1) for s in range(17)]
def find(table, s0, inp, limit, goal):
    for t, h, s, cells in machine(table, s0, inp, limit):
        if goal(h, s, cells):
            return 0
    return 1 if table[s, h in cells] is None else 2

def reset_goal(h, s, tape):
    return s == 1 and len(tape) == 6 and rel(h, tape) == pair(11, 3)

boot, reset = [0, 0, 0], [0, 0, 0]
for cell in choices:
    board[9, 0] = cell
    for start in range(17):
        boot[find(board, start, set(), 20_000, odd_input)] += 1
    reset[find(board, 9, signal(7, 5), 20_000, reset_goal)] += 1
assert sum(boot) == 17*69 and sum(reset) == 69
print('20,000 steps, blank to any standard odd p,q >= 3, hit / halt / unresolved:', *boot)
print('20,000 steps, signal(7,5) to pair(11,3), hit / halt / unresolved:', *reset)
