"""Integer-only audit of fifteen mandatory nonprincipal character families."""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from math import gcd, isqrt, prod
from pathlib import Path

N = 176400
T = isqrt(N)
SCREEN = (210, 143, 323)
BIAS = ((11, 65), (13, 60), (17, 55), (19, 50))
SEED = {15: 2, 35: 3}


def sieve(n):
    flags = bytearray([1])*n
    flags[:2] = b'\0\0'
    for p in range(2, isqrt(n)+1):
        if flags[p]:
            flags[p*p::p] = bytes(len(flags[p*p::p]))
    return flags


def characters():
    # The local signs at 4 and 8 may be multiplied to give the other
    # primitive quadratic at 8. Each remaining factor occurs at most once.
    tables = {3: (0, 1, -1), 4: (0, 1, 0, -1), 5: (0, 1, -1, -1, 1),
              7: (0, 1, 1, -1, 1, -1, -1), 8: (0, 1, 0, -1, 0, -1, 0, 1)}
    result = {}
    for mask in product(range(2), repeat=5):
        factors = [p for p, b in zip(tables, mask) if b]
        f = prod(factors)//(4 if 4 in factors and 8 in factors else 1)
        if f > T:
            continue
        chi = tuple(prod(tables[p][x % p] for p in factors) for x in range(f))
        if chi[-1] != -1:
            continue
        assert f not in result and N % f == 0 and chi[1] == 1
        assert all(abs(chi[x]) == (gcd(x, f) == 1) for x in range(f))
        assert all(chi[x*y % f] == chi[x]*chi[y] for x in range(f) for y in range(f))
        # No proper divisor carries the same values on all units.
        for d in range(1, f):
            if f % d == 0:
                assert any(chi[x] == -1 and x % d == 1 % d for x in range(f))
        result[f] = chi
    assert len(result) == 15
    return dict(sorted(result.items()))


def encode(s):
    return ''.join(f'{x}\n' for x in sorted(s)).encode('ascii')


def candidate_products(primes):
    # Only a construction device. Every test is recomputed from the output.
    rows = []
    for p in sorted(primes):
        if p > T:
            break
        if p*p <= T:
            continue
        for r in range(p, (N-1)//p+1):
            if r in primes:
                rows.append((p*r, p, r))
    return sorted(rows)


def witness(f, chi, primes, rows):
    d = {p for p in primes if chi[p % f] == 1}
    keep = primes - d
    assert all(N-x not in keep for x in keep)
    seed = SEED.get(f, 1)

    def priority(row):
        x = row[0]
        first = sha256(f'{seed}/{x}'.encode('ascii')).digest()[:4]
        score = int.from_bytes(first, 'big') % 1000000
        return score+10000*sum(b for p, b in BIAS if (N-x) % p == 0)

    a, used = set(), Counter()
    for x, p, r in sorted(rows, key=priority):
        if N-x in a or 2*x == N or N-x in keep:
            continue
        if used[p] >= T or (r <= T and used[r] >= T):
            continue
        a.add(x)
        used[p] += 1
        if p != r and r <= T:
            used[r] += 1
        if len(a) == len(d):
            break
    assert len(a) == len(d)
    assert all(2 <= x < N and x not in primes for x in a)
    final = keep | a
    assert len(final) == len(primes) and all(N-x not in final for x in final)
    return d, a


def square(row):
    # Multiplicative convolution on Z/qZ. All nonunits have coefficient zero.
    q = len(row)
    out = [0]*q
    nz = [(x, v) for x, v in enumerate(row) if v]
    for i, (x, v) in enumerate(nz):
        out[x*x % q] += v*v
        for y, w in nz[:i]:
            out[x*y % q] += 2*v*w
    return out


def all_tests(f, chi, d, a, units, table_dir):
    depths, failed, cert = Counter(), [], []
    max_principal = 0
    for q, group in units.items():
        row = [0]*q
        for x in d:
            row[x % q] += 1
        for x in a:
            row[x % q] -= 1
        for r in range(q):
            if gcd(r, q) != 1:
                row[r] = 0
        principal = abs(sum(row))
        max_principal = max(max_principal, principal)
        assert principal <= T
        scale, gap = 1, 0
        if q % f == 0:
            # Remove just this lift. Its orthogonal complement is unaffected
            # except for multiplication by the positive group order.
            lift = [chi[r % f] if gcd(r, q) == 1 else 0 for r in range(q)]
            scale = len(group)
            assert sum(lift) == 0 and sum(x*x for x in lift) == scale
            gap = sum(x*y for x, y in zip(row, lift))
            assert gap > T
            failed.append(q)
            row = [scale*x-gap*y for x, y in zip(row, lift)]
        # Includes the principal character. No floating point Fourier
        # transform or numerical approximation of a root of unity is used.
        bound = scale*T
        for j in range(13):
            mass = sum(map(abs, row))
            if mass <= bound:
                break
            assert j < 12, (f, q, 'power bound inconclusive')
            row = square(row)
            bound *= bound
        depths[j] += 1
        cert.append((q, principal, gap, scale, j, mass, bound))
    assert failed == list(range(f, T+1, f))
    data = 'q,principal_gap,removed_gap,scale,squarings,mass,bound\n'
    data += ''.join(','.join(map(str, r))+'\n' for r in cert)
    if table_dir:
        (table_dir/f'tests-{f}.csv').write_bytes(data.encode('ascii'))
    return dict(max_principal=max_principal, failed_lifts=failed, depth_counts=dict(sorted(depths.items())),
                passed=sum(map(len, units.values()))-len(failed),
                test_log_sha256=sha256(data.encode('ascii')).hexdigest())


def exclude(f, chi, d, primes):
    keep = primes-d
    good = {x for x in range(2, N) if x not in primes and 2*x != N and
            N-x not in keep and chi[x % f] == 1}
    assert all(N-x not in good for x in good)
    clean = {x for x in good if gcd(x, prod(SCREEN)) == 1}
    debit = sum(gcd(x, q) != 1 for q in SCREEN for x in d)
    cap = len(clean)+debit+(1+len(SCREEN))*T
    assert len(d) > cap
    return dict(positive=len(good), alone_margin=len(d)-len(good)-T,
                screened_positive=len(clean), principal_debit=debit,
                allowed=cap, margin=len(d)-cap)


def run(table_dir=None):
    if table_dir:
        table_dir.mkdir(parents=True, exist_ok=True)
    assert N == T*T and all(1 <= q <= T for q in SCREEN)
    p = {i for i, flag in enumerate(sieve(N)) if flag}
    # A second primality check by trial division over every integer.
    assert p == {x for x in range(2, N) if all(x % j for j in range(2, isqrt(x)+1))}
    rows = candidate_products(p)
    chars = characters()
    units = {q: [i for i in range(q) if gcd(i, q) == 1] for q in range(1, T+1)}
    for q, group in units.items():
        # Two failures at the same modulus cannot name the same character.
        lifts = [tuple(c[x % f] for x in group) for f, c in chars.items() if q % f == 0]
        assert len(set(lifts)) == len(lifts)
    results = []
    for f, chi in chars.items():
        d, a = witness(f, chi, p, rows)
        error = len(d) - sum(chi[x % f] for x in a)
        assert error > T
        if table_dir:
            for name, subset in [('D', d), ('A', a)]:
                (table_dir/f'{name}-{f}.txt').write_bytes(encode(subset))
        results.append(dict(conductor=f, seed=SEED.get(f, 1), size=len(d), primitive_gap=error,
                            D_sha256=sha256(encode(d)).hexdigest(), A_sha256=sha256(encode(a)).hexdigest(),
                            obstruction=exclude(f, chi, d, p), **all_tests(f, chi, d, a, units, table_dir)))
    last = results[-1]
    assert last['conductor'] == T and last['obstruction']['alone_margin'] == 393
    assert last['passed'] == 53655 and last['primitive_gap'] == 10584
    return dict(N=N, C=0, T=T, primes=len(p), pairs_of_modulus_and_character=sum(map(len, units.values())),
                shared_principal_moduli=SCREEN, minimum_extra_tests_for_these_families=len(chars),
                min_margin=min(r['obstruction']['margin'] for r in results), witnesses=results)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tables', type=Path, help='Write both sets and all 420 integer bounds per example.')
    print(json.dumps(run(parser.parse_args().tables), indent=2))
