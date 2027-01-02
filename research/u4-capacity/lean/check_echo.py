"""Independent audit. Reads the witness but imports no project code."""

from collections import Counter
import csv
from hashlib import sha256
import json
from math import gcd, isqrt, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parent
N = 176400
T = 420


def integers(name):
    xs = [int(i) for i in (ROOT/name).read_text(encoding='ascii').splitlines()]
    assert xs == sorted(set(xs)) and min(xs) >= 2 and max(xs) < N
    return set(xs)


def trial(x):
    return x >= 2 and all(x % d for d in range(2, isqrt(x)+1))


def capacity(primes, cert, d, a):
    # Enumerate both possible endpoints for each x < N/2. The midpoint is
    # ineligible under the condition that an element can pair with itself.
    small = sorted(x for x in primes if x <= 43)
    moduli = (19, 205, 258, 259, 341, 377, 391)
    assert prod(small) == prod(moduli) and max(moduli) <= T
    assert len(small) == 14 and len(moduli) == 7
    assert set(map(int, cert['principal_nonunit_counts_D_A'])) == set(moduli)
    hist = Counter()
    for x in range(1, N//2):
        eligible = [v for v in (x, N-x) if v > 1 and v not in primes
                    and all(v % p for p in small)]
        hist[len(eligible)] += 1
        assert len(a.intersection(eligible)) == int(bool(eligible))
    assert (hist[1], hist[2]) == (7083, 972)
    assert cert['slots'] == hist[1]+hist[2] == 8055
    assert cert['upper'] == 8055 + 7*T + 14 == len(a)
    for q in moduli:
        factors = {p for p in small if q % p == 0}
        bad_d = {x for x in d if x % q == 0 or gcd(x, q) > 1}
        bad_a = {x for x in a if any(x % p == 0 for p in factors)}
        assert bad_d == factors and len(bad_a) == len(factors)+T
        assert cert['principal_nonunit_counts_D_A'][str(q)] == [len(bad_d), len(bad_a)]
    print('Upper bound OK. 7083 + 972 + 7*420 + 14 = 11009.', flush=True)


def all_tests(d, a, summary):
    with (ROOT/'echo-powers.csv').open(encoding='ascii', newline='') as f:
        saved = [tuple(map(int, row.values())) for row in csv.DictReader(f)]
    assert len(saved) == T and T*T == N
    depth = Counter()
    total = 0
    for i, (q, phi, principal, j, mass, bound) in enumerate(saved, 1):
        assert i == q and 0 <= j <= 3
        c = Counter(x % q for x in a)
        c.subtract(x % q for x in d)
        units = [i for i in range(q) if gcd(q, i) == 1]
        assert phi == len(units)
        # Opposite sign convention from the generator. The ordered double
        # sum is evaluated directly, without symmetry or Fourier rounding.
        w = [c[i] if gcd(q, i) == 1 else 0 for i in range(q)]
        assert abs(sum(w)) == principal <= T
        for step in range(j):
            assert sum(map(abs, w)) > T**(2**step)
            out = [0]*q
            for x in units:
                for y in units:
                    out[(x*y) % q] += w[x]*w[y]
            w = out
        assert sum(map(abs, w)) == mass <= bound == T**(2**j)
        depth[str(j)] += 1
        total += phi
    assert total == summary['tests'] == 53656 and depth == summary['depths']
    print('All 420 integer bounds OK. They cover 53656 character tests.', flush=True)


def modular(x, y, q):
    # First reduce the two lists, then convolve the two histograms.
    a = [0]*q
    b = [0]*q
    for i in x:
        a[i % q] += 1
    for i in y:
        b[i % q] += 1
    z = [0]*q
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                z[(i+j) % q] += ai*bj
    return z


def verify_offsets(primes, d, a, s, data):
    k, h = len(d), len(primes)
    assert data['normalization'] == k*h
    assert sum(N-x in primes for x in d) == data['exact_target_before']
    assert sum(N-x in s for x in a) == data['exact_target_after'] == 0
    m = data['model_modulus']
    assert m == 510510
    worst = (0, 0, 0)
    old = {}
    for t in range(1, T+1):
        g = gcd(t, m)
        if g not in old:
            old[g] = modular(d, primes, g)
        for j, v in enumerate(modular(a, s, t)):
            worst = max(worst, (abs(t*v-g*old[g][j % g]), t, j))
    assert list(worst) == data['worst_absolute_scaled_error_t_residue']
    # Verify the exact sums by translating an indicator bitset. No packed
    # polynomial multiplication is used here.
    aa = sum(1 << x for x in a)
    ss = sum(1 << (N-x) for x in s)
    hits = {}
    assert data['separate_prime_band'] == [421, 500]
    assert [v[0] for v in data['per_prime']] == [p for p in range(421, 501) if trial(p)]
    assert data['primes'] == len(data['per_prime'])
    for p, err, mod, cnt, subtotal in data['per_prime']:
        row = modular(a, s, p)
        assert err == max(abs(p*v-k*h) for v in row) and 2*err < k*h
        assert row[N % p] == mod
        all_count = pop_count = num = 0
        for l in range(1, N//p+1):
            for offset in (-p*l, p*l):
                y = N+offset
                shifted = ss << offset if offset > 0 else ss >> (-offset)
                value = (aa & shifted).bit_count()
                all_count += value
                if 12*N*value >= k*h:
                    assert y not in hits and 0 < y < 2*N and y % 2 == 0
                    hits[y] = value
                    pop_count += value
                    num += 1
        assert (mod, subtotal, cnt) == (all_count, pop_count, num)
    assert data['distinct_sums'] == len(hits)
    assert data['representations'] == sum(hits.values())
    assert data['min_count'] == min(hits.values())
    print('Shift counts OK.', len(hits), 'distinct sums and', sum(hits.values()), 'ordered pairs.')


def main():
    if not __debug__:
        raise RuntimeError('Run without -O.')
    data = json.loads((ROOT/'echo-checks.json').read_bytes())
    names = {'echo-D.txt', 'echo-A.txt', 'echo-powers.csv'}
    assert names == set(data['sha256'])
    for f in names:
        assert sha256((ROOT/f).read_bytes()).hexdigest() == data['sha256'][f]
    assert data['N'] == N and data['C'] == 0 and data['tolerance'] == T
    p = {x for x in range(2, N) if trial(x)}
    d, a = integers('echo-D.txt'), integers('echo-A.txt')
    assert d <= p and p.isdisjoint(a) and len(a) == len(d) == data['optimum'] == 11009
    s = (p-d) | a
    assert len(s) == len(p) == data['primes'] == 16030
    assert s.isdisjoint({N-x for x in s})
    capacity(p, data['capacity'], d, a)
    all_tests(d, a, data['convolution_checks'])
    verify_offsets(p, d, a, s, data['offsets'])


if __name__ == '__main__':
    main()
