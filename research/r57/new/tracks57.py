"""Small arithmetic cross-check of the windows in TrackExact57.
The Lean proofs are independent of this enumeration."""
from math import isqrt, lcm
from itertools import combinations

def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))

def window(periods):
    cycle = lcm(*periods)
    start = max([4] + [10 - p for p in periods])
    for i in range(start, 438):
        if prime(i) != prime(i + cycle):
            return i + cycle - 1
    raise AssertionError(periods)

def check():
    for r, want in enumerate([4, 24, 48, 214, 426, 436, 436, 436]):
        choices = [s for n in range(r+1) for s in combinations(range(1,8), n)]
        best = max(choices, key=window)
        assert window(best) == want
        print(r, want, best)
    print('PASS: independent arithmetic check only')

if __name__ == '__main__':
    check()
