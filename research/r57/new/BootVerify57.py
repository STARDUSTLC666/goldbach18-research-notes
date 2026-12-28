"""Independent finite illustration. The Lean theorems do not depend on it."""
from math import isqrt

TABLE = """
1RP1LF 0LA1RG 0LP1LC 0LF0RQ 1LB0LJ 1LQ0RO
0RO0RH 0LK1RI 0LJ1RH 1LP1LJ 1RP1LL 1RN1LM
1RN1LK 0RO1RN 0RD1RR 0RO1LC 1LE1RQ ---1RB
""".split()
assert len(TABLE) == 18

def pair(p, q):
    return 'O', set(range(p+1)) | set(range(p+2, p+q+3))

def output(n):
    return 'R', {-1} | set(range(1, n+1))

def act(x):
    s, tape = x
    row = TABLE[ord(s)-65]
    return row[3:] if 0 in tape else row[:3]

def step(x):
    s, tape = x
    w, d, z = act(x)
    assert z != '-'
    t = (tape | {0}) if w == '1' else (tape - {0})
    return z, {i+(1 if d == 'L' else -1) for i in t}

def walk(x, n):
    for _ in range(n):
        x = step(x)
    return x

def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n)+1))

def passes(n):
    return n in (2, 3) or n%6 in (1, 5)

def first_target(x, y):
    for n in range(1, 1000):
        x = step(x)
        if x == y:
            return n
    raise AssertionError('sample bound exceeded')

def check():
    assert walk(('F', set()), 32) == pair(2,2)
    for q in range(2, 72):
        assert walk(pair(1,q), 6) == output(q+1)
        assert act(output(q+1)) == '---'
    count = 0
    for p in range(2, 41):
        for q in range(2, 41):
            if passes(p) and passes(q):
                assert walk(pair(p,q), 6*(p+q)+12) == pair(p+q,2)
            else:
                first_target(pair(p,q), pair(p-1,q+1))
            if max(p,q) < 25:
                assert (passes(p) and passes(q)) == (prime(p) and prime(q))
            count += 1
    print('Checked startup, 70 unit inputs and', count, 'ordered pair samples.')
    print('First incorrect routing decisions in the simulated update sequence')
    p, q, t, errors = 2, 2, 32, 0
    while errors < 7:
        hit = passes(p) and passes(q)
        u, v = (p+q, 2) if hit else (p-1, q+1)
        elapsed = first_target(pair(p,q), pair(u,v))
        if hit != (prime(p) and prime(q)):
            print(f't={t:6d}   ({p},{q}) -> ({u},{v})   elapsed={elapsed}')
            errors += 1
        t, p, q = t+elapsed, u, v

if __name__ == '__main__':
    check()
