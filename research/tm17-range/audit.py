#!/usr/bin/env python3
"""Independent finite checks only.  Absolute head and sparse set of ones."""
from math import isqrt
from pathlib import Path

rows = Path(__file__).with_name("table.txt").read_text().strip().split("_")
assert len(rows) == 17 and all(len(row) == 6 for row in rows)
table = {}
for j, row in enumerate(rows):
    for bit in (0, 1):
        write, direction, dest = row[3*bit:3*bit+3]
        assert direction in "LR" and write in "01" and "A" <= dest <= "Q"
        table[chr(65+j), bit] = write == "1", 1 if direction == "R" else -1, dest

def prime(n):
    return n > 1 and all(n % i for i in range(2, n))

def block(start, length):
    return set(range(start, start+length))

def trial_layout(n, d, left=0):
    assert 1 <= d < n
    return block(left+1, n+1) - {left+n+1-d}

def config_from(m, n, d):
    # m is the number of integers before the left boundary.
    return "B", m+n+2, trial_layout(n, d, m)

def path(start, limit=250_000):
    s, h, bits = start
    bits = bits.copy()
    for t in range(limit):
        yield t, s, h, bits
        w, dh, s = table[s, h in bits]
        if w:
            bits.add(h)
        else:
            bits.discard(h)
        h += dh
    raise AssertionError(("limit", start))

def cost(n, d):
    # Independent counter recurrence, using the live remainder.
    total = 0
    for k in range(d, 0, -1):
        total += k + 3
        rem = 0
        for i in range(1, n-k):
            rem += 1
            wrapped = rem == k
            rem %= k
            total += 2*(i+k-1-rem) + (9 if wrapped else 7)
        if rem == k-1:
            assert n % k == 0
            return total + n-k+3, k-1
        assert n % k != 0
        total += n+2
    raise AssertionError(n)

def verify_trial(n, d):
    expected_cost, a = cost(n, d)
    assert a+1 == max(j for j in range(1, d+1) if n % j == 0)
    minfac = min(j for j in range(2, n+1) if n % j == 0)
    assert (a == 0) == (d < minfac)
    assert ((a == 0) == prime(n)) == (prime(n) or d >= minfac)
    assert (a == n//minfac-1) == (d >= n//minfac)
    reached = False
    for t, state, h, bits in path(config_from(0, n, d)):
        if d == n-1 and state == "B" and h == n+2 and not reached:
            k = next(i for i in range(1, n+2) if i not in bits)
            if 2*k <= n+1 and bits == trial_layout(n, n-k):
                assert 3*t == k*(k-1)*(3*n+10-2*k)
        if state == "D":
            assert not reached
            assert (t, h, bits) == (expected_cost, n+2-a, block(1, n+1)), (n, d, t, h, a)
            reached = True
            if a == 0:
                return t, t
        if reached and (state, h) == ("P", 0):
            assert bits == block(1, n+1)
            assert t == expected_cost+n-a+2
            return expected_cost, t

def point(p, q):
    return "M", p+1, {1} | block(3, p-1) | block(p+3, q+1)

def verify_pair(p, q, d, second):
    if second:
        assert prime(p)
        start = "B", p+q+4, block(1, p+1) | trial_layout(q, d, p+2)
    else:
        start = "B", p+2, trial_layout(p, d) | block(p+3, q+1)
    goal = point(p+q-1, 3) if prime(p) and prime(q) else point(p-1, q+1)
    for t, state, h, bits in path(start):
        if (state, h, bits) == goal:
            return t

def raw_tests():
    for n in range(1, 21):
        outside = block(1, n) | {-3, n+5}
        for t, s, h, bits in path(("B", n+2, outside)):
            assert (s, h, bits) == ("M" if t % 2 else "B", n+2-t%2, outside)
            if t == 200:
                break
        for t, s, h, bits in path(("B", n+1, block(1, n))):
            if t >= n+2:
                assert (s, h, bits) == ("H", -1-(t-n-2), {0, n})
            if t == n+2+200:
                break
    start = "B", 11, block(1, 6) | block(8, 3)
    assert start == config_from(0, 9, 3)
    for t, s, h, bits in path(start):
        if s == "D":
            assert (t, h, bits) == (cost(9, 3)[0], 9, block(1, 10))
            break
    print("entry at second zero n=1..20, 201 samples each, B0/M0 cycle")
    print("entry at first zero, uncapped left drift n=1..20, 201 samples each")
    print("entry at first zero, uncapped right (p,q,k)=(5,3,3) tests 9 at divisor 3, D1 at t="+str(t))

def main():
    trials = pairs = 0
    for n in range(2, 51):
        caps = {1, n-1, max(1, n-2), max(1, n-3), isqrt(n)}
        if n <= 20:
            caps.update(range(1, n))
        data = {d: verify_trial(n, d) for d in sorted(caps)}
        trials += len(caps)
        full, old = data[n-1]
        fast, new = data[isqrt(n)]
        assert n**3 <= 6*full and fast <= isqrt(n)*(n**2+7*n)
        if n >= 3:
            assert fast+n < full and new < old
        if n in (2, 3, 4, 5, 8, 9, 10, 12, 25, 31, 46, 49, 50):
            print(f"n={n:2d}  gate {full:5d} -> {fast:5d}  joined {old:5d} -> {new:5d}")
    for p in range(2, 17):
        for q in range(3, 16):
            if (p+q) % 2:
                continue
            for second in [False, True] if prime(p) else [False]:
                n = q if second else p
                for d in sorted({isqrt(n), max(1, n-2), max(1, n-3)}):
                    if not prime(n) and not any(n % j == 0 for j in range(2, d+1)):
                        continue
                    assert verify_pair(p, q, d, second) > 0
                    pairs += 1
    print(f"{trials} finite trials, {pairs} finite pair continuations")
    raw_tests()

if __name__ == "__main__":
    main()
