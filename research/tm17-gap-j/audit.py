"""Arithmetic trial costs used only to generate proof terms."""
from math import isqrt


def prime(n):
    return n > 1 and all(n % j for j in range(2, isqrt(n)+1))


def trial(n):
    cost = 0
    for d in range(n-1, 0, -1):
        t = n-d-1
        cost += d+3
        for i in range(t):
            b = d-1-i%d
            cost += 2*(i+b)+7 if b else 2*(i+d)+9
        if n % d == 0:
            assert (d == 1) == prime(n)
            return cost+t+4, d-1
        cost += n+2
    raise ValueError(n)
