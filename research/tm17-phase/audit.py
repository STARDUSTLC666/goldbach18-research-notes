"""Finite cross-check, using absolute tape coordinates and no Lean files."""
from pathlib import Path
from functools import lru_cache

ROWS = Path(__file__).with_name("table.txt").read_text().strip().split("_")
assert len(ROWS) == 17 and all(len(s) == 6 for s in ROWS)
RULE = {chr(65 + i) + str(b): row[3*b:3*b+3]
        for i, row in enumerate(ROWS) for b in range(2)}
assert {k for k, a in RULE.items() if a == "---"} == {"C0", "C1", "D1", "E1", "P0", "P1"}
STEPS = 0


def move(config, t):
    global STEPS
    state, x, data = config
    w = data.copy()
    for i in range(t):
        op = RULE[state + ("1" if x in w else "0")]
        assert op != "---", (i, t, state, x, w)
        if op[0] == "1":
            w.add(x)
        else:
            w.discard(x)
        state, x = op[2], x + (1 if op[1] == "R" else -1)
    STEPS += t
    return state, x, w


def divisor(n, limit):
    return max(j for j in range(1, limit+1) if n % j == 0)


@lru_cache(None)
def trial(n, limit):
    """Independent count by descending denominators."""
    last = divisor(n, limit)
    time = 0
    for d in range(limit, last-1, -1):
        t = n-1-d
        time += d+3
        for i in range(t):
            residue = i % d
            if residue == d-1:
                time += 2*(i+d)+9
            else:
                time += 2*(i+d-residue-1)+7
        time += t+4 if d == last else n+2
    return time


def point(p, q, extra):
    return "B", p+2, extra | {1, 2} | set(range(p+3, p+q+4))


def accept(p, q, extra):
    return "D", p+q+4, extra | set(range(1, p+2)) | set(range(p+3, p+q+4))


def check_reload(p, q):
    n = p+q
    extra = {-3, -2, n+7, n+9}
    target = accept(p, q, extra)
    tail = extra | {n+3, n+4, n+5}
    merged = set(range(1, n+2)) | tail
    middle = move(target, q+5)
    assert middle == ("I", p+1, merged)
    short = "B", n+2, set(range(1, p+3)) | tail
    after = move(middle, 2*(q-2)+9)
    assert after == move(short, q+2)
    a = divisor(n, q-1)-1
    if q >= 3 and n % 2 == 0:
        assert a > 0
    result = move(after, trial(n, q-1)-(q+2))
    assert result == ("D", n-a+2, merged), (p, q, a, result)
    if (p, q) in [(5, 3), (13, 7), (17, 11)]:
        print(p, q, "D0 to D1", 2*q+8+trial(n, q-1), "steps, divisor", a+1)


def check_prime(p, q):
    n = p+q
    extra = {-4, n+7}
    cost = trial(p, p-1)+q+6+trial(q, q-1)
    assert move(point(p, q, extra), cost) == accept(p, q, extra)


def check_two():
    t = 24
    v = move(point(2, 2, set()), t)
    for i in range(41):
        p = 2*i+2
        assert v == accept(p, 2, set())
        if i in (0, 1, 2, 3, 40):
            print("q=2 stage", i, "p", p, "time", t)
        ns = p*p+11*p+36
        v = move(v, ns)
        t += ns


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    primes = [p for p in range(2, 32) if divisor(p, p-1) == 1]
    for p in primes:
        for q in primes:
            check_prime(p, q)
    print("double-prime paths", len(primes)**2)
    for p in range(0, 26):
        for q in range(2, 26):
            check_reload(p, q)
    print("reload paths", 26*24)
    for q in range(2, 26):
        assert move(point(1, q, set()), 1) == ("E", 2, point(1, q, set())[2])
    print("synthetic boundary halts", 24)
    check_two()
    print("simulated transitions", STEPS)
