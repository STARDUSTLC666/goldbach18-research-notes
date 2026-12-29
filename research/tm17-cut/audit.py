"""Finite cross-check. Keep the entire reachable set, independently of best()."""
from math import isqrt

def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p) + 1))

answers = [12, 12, 98, 98, 308, 308, 556, 556, 556, 556, 962, 962, 1832, 1832]
all_pairs = {n: [q for q in range(2, n-1) if prime(q) and prime(n-q)]
             for n in range(6, max(answers)+1, 2)}
for cap, expected in enumerate(answers):
    reachable = set(all_pairs[6])
    for n in range(8, expected+1, 2):
        old = reachable
        reachable = {q for q in all_pairs[n] if any(q <= t + cap for t in old)}
        if not reachable:
            break
    assert n == expected and not reachable and old and all_pairs[n]
    p = all_pairs[n][0]
    print(f'cap {cap:2d}   blocked {n:4d}   previous max {max(old):3d}   witness {p}+{n-p}')

for n, pairs in all_pairs.items():
    for p in range(max(0, n//2 - 2), n):
        if n <= 2*p + 1 or (n <= 2*p+3 and p % 2):
            assert not pairs or any(q <= p for q in pairs)
print('Checked sufficient cutoff for every even n from 6 through 1832.')
