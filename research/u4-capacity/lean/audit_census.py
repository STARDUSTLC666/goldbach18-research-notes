"""Reconstruct the fixed family. All acceptance tests use integers."""
import argparse
from base64 import b64decode, b64encode
from collections import Counter
import csv
from hashlib import sha256
from math import gcd, isqrt, prod
from pathlib import Path
from zlib import compress, decompress

from audit_relay import sieve, square

ROOT = Path(__file__).resolve().parent
BASE = (19, 23, 29, 31, 37)


def build(n, extra, seed, w1, w2):
    t = isqrt(n)
    primes = {p for p, ok in enumerate(sieve(n)) if ok}
    small = sorted(p for p in primes if p <= 37 or p in extra)
    mask = prod(small)
    rough = {x for x in range(2, n) if x not in primes and 2*x != n and gcd(x, mask) == 1}
    singles = {x for x in rough if n-x not in rough}
    pairs = [(x, n-x) for x in sorted(rough) if x < n-x and n-x in rough]

    def rank(x):
        return int.from_bytes(sha256(f'{seed}/{x}'.encode('ascii')).digest()[:6], 'big') % 1000000

    def cost(x):
        weights = [(41, 4500000), (43, 4500000), (47, 3000000), (53, 2000000),
                   (59, 800000), (61, 400000), (67, 200000)]
        return rank(x)+sum(w for p, w in weights if x % p == 0)

    a = singles | {min(z, key=lambda x: (cost(x), x)) for z in pairs}
    for p in reversed(small):
        quota = t+1 if p >= 19 else 1
        if t == 437 and p in (17, 19, 23):
            quota = (t+2)//2 + int(p == 23)
        candidates = [x for x in range(p, n, p) if x not in primes and 2*x != n and
                      n-x not in rough and gcd(x, mask//p) == 1]
        for x in sorted(candidates, key=cost):
            if n-x not in a:
                a.add(x)
                quota -= 1
                if not quota:
                    break
        assert quota == 0, (n, p)
    d = {n-x for x in a if n-x in primes} | {p for p in primes if p <= t}
    for x in sorted(primes):
        if n-x in primes and x not in d and n-x not in d:
            d.add(min((x, n-x), key=lambda y: (rank(y), y)))

    def order(x):
        return (rank(x)-w1*sum((n-x) % p == 0 for p in (11, 13, 17))
                - w2*sum((n-x) % p == 0 for p in (19, 23, 29, 31, 37, 41, 43)))

    d.update(sorted(primes-d, key=lambda i: (order(i), i))[:len(a)-len(d)])
    s = (primes-d) | a
    assert len(d) == len(a) and len(s) == len(primes) and not any(n-x in s for x in s)
    assert d <= primes and all(2 <= x < n and x not in primes for x in a)
    moduli = (17*19, 13*23, 11*29, 7*31, 5*37, 6*extra[0], *extra[1:])
    # The first 35 cases use unit weights. For t=437 the last three
    # moduli all receive weight 1/2. Keep the ordinary list separately.
    triangle = ()
    if t == 437:
        moduli = (377, 341, 259, 205, 258, 47)
        triangle = (323, 391, 437)
    assert prod(moduli)*((17*19*23) if triangle else 1) == mask
    assert max(moduli+triangle) <= t
    for q in moduli:
        assert sum(gcd(x, q) > 1 for x in a)-sum(gcd(x, q) > 1 for x in d) == t
    upper = len(singles)+len(pairs)+len(moduli)*t+len(small)
    if triangle:
        assert sorted(sum(gcd(x, q) > 1 for x in a) for q in triangle) == [438, 439, 439]
        upper += (3*t)//2
        extra_slots = []
        for p in (17, 19, 23):
            covered = {min(x, n-x) for x in a}
            free = {min(p*r, n-p*r) for r in primes if r > t and p*r < n and 2*p*r != n}
            extra_slots.append(len(free-covered))
        assert min(extra_slots) >= 219
        assert [sum(x % p == 0 for x in a) for p in small[:9]] == [1]*6+[219, 219, 220]
        print('Unused slots at 17,19,23', n, extra_slots, flush=True)
    assert upper == len(a)
    bits = bytearray((n+7)//8)
    for x in s:
        bits[x//8] |= 1 << (x % 8)
    return d, a, bits, [n, t, len(primes), len(singles), len(pairs),
                         ' '.join(map(str, moduli)), ' '.join(map(str, triangle)), len(small), upper]


def certify(n, d, a, logs):
    total = 0
    depth = Counter()
    for q in range(1, isqrt(n)+1):
        row = [0]*q
        for x in d:
            row[x % q] += 1
        for x in a:
            row[x % q] -= 1
        phi = 0
        for v in range(q):
            if gcd(v, q) == 1:
                phi += 1
            else:
                row[v] = 0
        for j in range(6):
            mass = sum(map(abs, row))
            if mass*mass <= n**(1 << j):
                break
            assert j < 5, (n, q)
            row = square(row)
        total += phi
        depth[j] += 1
        logs.append(f'{n},{q},{phi},{j},{mass}\n')
    return total, max(depth)


def run(out):
    cases = ['N,floor_sqrt,prime_count,single_slots,double_slots,unit_moduli,half_moduli,prime_factors,maximum,tests,max_j,mask_sha256\n']
    logs = ['N,q,phi,j,mass\n']
    sets = []
    if out:
        out.mkdir(parents=True, exist_ok=True)
    with (ROOT/'census-recipes.csv').open(encoding='ascii') as src:
        rows = list(csv.DictReader(src))
    assert [int(row['N']) for row in rows] == [420*k for k in range(420, 457)]
    all_tests = 0
    for row in rows:
        n = int(row['N'])
        extra = list(map(int, row['extras'].split()))
        d, a, bits, record = build(n, extra, int(row['seed']), int(row['w1']), int(row['w2']))
        assert len(a) == int(row['claimed_maximum'])
        total, depth = certify(n, d, a, logs)
        all_tests += total
        record += [total, depth, sha256(bits).hexdigest()]
        cases.append(','.join(map(str, record))+'\n')
        sets.append(str(n)+' '+b64encode(compress(bytes(bits), 9)).decode('ascii')+'\n')
        print(n, len(a), total, depth, flush=True)
    for filename, lines in [('census-cases.csv', cases), ('census-powers.csv', logs),
                            ('census-sets.txt', sets)]:
        data = ''.join(lines).encode('ascii')
        if out:
            (out/filename).write_bytes(data)
        elif filename == 'census-sets.txt':
            # Compare raw masks, allowing for differences between zlib versions.
            old = (ROOT/filename).read_text(encoding='ascii').splitlines()
            for x, y in zip(old, lines, strict=True):
                u, v = x.split()
                p, q = y.split()
                assert u == p and decompress(b64decode(v)) == decompress(b64decode(q))
        else:
            assert data == (ROOT/filename).read_bytes()
    print('Checked', len(rows), 'cases,', len(logs)-1, 'moduli,', all_tests, 'tests.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O.')
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--out', type=Path, help='Write the reconstructed tables to a separate directory.')
    run(ap.parse_args().out)
