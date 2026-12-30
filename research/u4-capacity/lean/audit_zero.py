"""Small exact checks for the estimates. These do not test any L-function zero."""
from fractions import Fraction
from itertools import product, combinations_with_replacement
from pathlib import Path
from math import isqrt
import json
import sys
import audit_mix


def abel():
    checks = 0
    steps = [(0, 0), (0, 1), (0, -1), (1, 0), (-1, 0)]
    for k in range(1, 5):
        weights = [w[::-1] for w in combinations_with_replacement(range(4), k)]
        for row in product(steps, repeat=k):
            a = b = top = 0
            for p, q in row:
                a += p
                b += q
                top = max(top, a*a+b*b)
            for w in weights:
                re = sum(t*x for t, (x, y) in zip(w, row))
                im = sum(t*y for t, (x, y) in zip(w, row))
                assert re*re + im*im <= w[0]**2 * top
                checks += 1
    return checks


def scales():
    checks = 0
    for t in range(2, 65):
        x = t**2
        for u in range(2, 2*t+1):
            r = Fraction(u, 2)
            height = t/r
            assert 1 <= height <= t and height**2 <= x
            assert x / height == t*r
            assert 2 * height + 5 <= x**2
            checks += 1
    return checks


def powers():
    # Split the von Mangoldt sum formally in the basis of symbols log p.
    # Use real nonprincipal quadratic characters at odd prime moduli.
    top = 256
    primes = {n for n in range(2, top+1) if all(n % i for i in range(2, isqrt(n)+1))}
    pp = {}
    for p in primes:
        k = p
        while k <= top:
            assert k not in pp
            pp[k] = p
            k *= p
    checks = 0
    for q in sorted(p for p in primes if 3 <= p <= 47):
        squares = {n*n % q for n in range(1, q)}
        def chi(n):
            return 0 if n%q == 0 else 1 if n%q in squares else -1
        assert any(chi(t) == -1 for t in range(1, q))
        assert all(chi(a*b) == chi(a)*chi(b) for a in range(q) for b in range(q))
        psi = dict.fromkeys(primes, 0)
        theta = psi.copy()
        tail = psi.copy()
        for n in range(1, top+1):
            if n in pp:
                p = pp[n]
                assert p in primes and n % p == 0 and p <= n
                psi[p] += chi(n)
            if n in primes:
                theta[n] += chi(n)
            for p in primes:
                k = p*p
                while k < n:
                    k *= p
                if k == n:
                    tail[p] += chi(n)
                assert psi[p]-theta[p] == tail[p]
            checks += 1
    return checks


def run():
    if not __debug__:
        raise SystemExit('Use Python without -O.')
    data = dict(abel=abel(), heights=scales(), character_prefixes=powers())
    path = Path(__file__).with_name('zero-checks.json')
    if '--write' in sys.argv:
        path.write_text(json.dumps(data, indent=2)+'\n')
    assert json.loads(path.read_text()) == data
    print('Exact Abel, height and prime-power checks', data, flush=True)
    if '--write' not in sys.argv:
        audit_mix.run()


if __name__ == '__main__':
    run()
