"""Independent candidate generator for CheckMerge64.lean, no external files.

A trace uses absolute integer positions and finite sets of ones. Its
comparison key translates both tapes to a head-relative origin.
"""
from functools import lru_cache
from math import isqrt


@lru_cache(None)
def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p)+1))


@lru_cache(None)
def gap(p, q, a):
    return all(not (prime(i) and prime(p+q-i)) for i in range(a+1, p+1))


@lru_cache(None)
def quiet(p, q):
    return gap(p, q, 1)


@lru_cache(None)
def compatible(p, q, a, b):
    if (p+q-a-b) % 2:
        return False
    if p+q > a+b:
        return compatible(a, b, p, q)
    while p+q < a+b:
        if quiet(p, q):
            return False
        p, q = p+q, 2
    return quiet(p, q) == quiet(a, b)


def bill(p, q, a):
    return sum(2*i+2 + (2*(p+q-i)+2 if prime(i) else 0)
               for i in range(a+1, p+1))


def early(p, q, n, a, b, m):
    s, t = p+q, a+b
    if s == t and p >= a and gap(p, q, a):
        return n < m + bill(p, q, a)
    if s < t and (gap(t-2, 2, a) or quiet(a, b)):
        return n < m + ((t-s)//2)*(s+t+4) + bill(t-2, 2, a)
    return False


def snap(row, p, q, n):
    head = 0
    state = 14
    ones = set(range(p+1)) | set(range(p+2, p+q+3))
    for _ in range(n):
        value = row.get(2*state + (head in ones))
        if not value:
            return None
        state, code = divmod(value-1, 4)
        if code % 2:
            ones.add(head)
        else:
            ones.discard(head)
        head += 1 if code >= 2 else -1
    return state, frozenset(i-head for i in ones)


def audit(row, p, q, n, a, b, m):
    if min(p, a) < 1 or min(q, b) < 2 or min(n, m) < 0:
        return False
    x = snap(row, p, q, n)
    if x is None or x != snap(row, a, b, m):
        return False
    return (not compatible(p, q, a, b)
            or early(p, q, n, a, b, m)
            or early(a, b, m, p, q, n))


if __name__ == '__main__':
    trim = {29:60, 28:7, 3:12, 5:16, 7:20, 9:19, 8:21, 10:21}
    strip = {29:7, 3:59}
    assert audit(trim, 2, 2, 8, 2, 6, 16)
    assert not compatible(2, 2, 2, 6)
    assert compatible(3, 4, 2, 5) and bill(3, 4, 2) == 18
    assert audit(strip, 2, 2, 0, 4, 2, 2)
    assert audit(strip, 4, 2, 2, 2, 2, 0)
    assert not audit(strip, 2, 2, 0, 2, 2, 0)
    print('trimRight', snap(trim, 2, 2, 8), snap(trim, 2, 6, 16))
    print('6 regression assertions passed')
