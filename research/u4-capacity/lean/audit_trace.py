"""Independent finite check of the reflection and twist identities. Standard library only."""

import cmath
from collections import Counter
import json
import math
from pathlib import Path


def characters(n, units):
    """Store phases as integers modulo phi. Adjoin one cyclic quotient at a time."""
    phi = len(units)
    H, rows = {1}, [{1: 0}]
    for a in units:
        if a in H:
            continue
        reps = [1]
        b = a
        while b not in H:
            reps.append(b)
            b = b * a % n
        d = len(reps)
        extended = []
        for row in rows:
            # The phase k on a has to solve d*k = row[b] modulo phi.
            assert phi % d == 0 and row[b] % d == 0
            for k in range(row[b]//d, phi, phi//d):
                extended.append({x * r % n: (y + j*k) % phi
                                 for x, y in row.items() for j, r in enumerate(reps)})
        H, rows = set(extended[0]), extended
        assert len(rows) == len(H)
    results = [tuple(r[u] for u in units) for r in rows]
    assert H == set(units) and len(set(results)) == len(results) == phi
    return results


def conductor(row, units, divisors):
    for d in divisors:
        values = {}
        if all(values.setdefault(u % d, t) == t for u, t in zip(units, row)):
            return d
    raise ValueError('conductor not found')


def weights(limit):
    primes = [0] * (limit + 1)
    lam = [0.0] * (limit + 1)
    for p in range(2,limit+1):
        if any(p % k == 0 for k in range(2,math.isqrt(p)+1)):
            continue
        primes[p] = 1
        j = p
        while j <= limit:
            lam[j] = math.log(p)
            j *= p
    return primes, lam


def check(limit=200):
    primes, lam = weights(limit)
    stats = Counter()
    for n in range(2,limit+1,2):
        L = math.log(n)
        units = [x for x in range(1,n) if math.gcd(x,n) == 1]
        phi = len(units)
        divisors = [x for x in range(1,n+1) if n % x == 0]
        chars = characters(n, units)
        idx = {c:i for i,c in enumerate(chars)}
        assert chars[0] == (0,)*phi
        cond = [conductor(c,units,divisors) for c in chars]
        assert cond[0] == 1 and min(cond[1:],default=2) > 1
        odd = {i for i,c in enumerate(chars) if c[-1] != 0}
        assert all(2*chars[i][-1] == phi for i in odd)
        assert n == 2 or len(odd)*2 == phi
        roots = [cmath.exp(2j*math.pi*k/phi) for k in range(phi)]
        def close(a,b):
            assert abs(a-b) <= 1e-9 * max(n*n,abs(a),abs(b)), (n,a,b)
        # For prime weights the only possible missing pair is the midpoint.
        pairs = sum(primes[x] * primes[n-x] for x in range(1,n))
        assert pairs == sum(primes[u]*primes[n-u] for u in units) + primes[n//2]
        stats['even_moduli'] += 1
        stats['characters'] += phi
        stats['midpoints'] += primes[n//2]
        for w in (primes, [x%7-3 for x in range(n+1)], lam):
            energy = [abs(sum(roots[t]*w[u] for t,u in zip(c,units)))**2 for c in chars]
            joint = sum(w[u]*w[n-u] for u in units)
            bias = sum(energy[i] if i in odd else -energy[i] for i in range(1,phi))
            close(bias+phi*joint, sum(w[u] for u in units)**2)
            stats['parity_checks'] += 1
            close(sum(energy),phi*sum(w[u]**2 for u in units))
            stats['parseval_checks'] += 1
        # Only Lambda weights are used below. The auxiliary split ensures both
        # conductors appear at small n even when the asymptotic cutoff is empty.
        cut = {i for i in range(1,phi) if cond[i]*len(divisors)*L**8 > phi}
        assert (phi-1-len(cut))*L**8 <= phi+1e-8
        cuts = [cut,{i for i in range(1,phi) if cond[i]**2 > n}]
        if 0 < len(cuts[1]) < phi-1:
            stats['mixed_auxiliary_cut_moduli'] += 1
        for j in sorted(odd):
            mate = [idx[tuple((x+y)%phi for x,y in zip(c,chars[j]))] for c in chars]
            assert {mate[i] for i in odd} == set(range(phi))-odd
            stats['odd_twists'] += 1
            for h, high in enumerate(cuts):
                part = [a if i in high else 0.0 for i,a in enumerate(energy)]
                bulk = sum(x if i in odd else -x for i,x in enumerate(part))
                close(sum(part[i]-part[mate[i]] for i in odd),bulk)
                stats['twist_checks'] += 1
                keep = {i for i in odd & high if mate[i] in high}
                E = set(sorted(keep)[::5])  # stress test. No size condition for the identity.
                matched = sum(energy[i]-energy[mate[i]] for i in keep-E)
                missing = sum(part[i]-part[mate[i]] for i in odd-(keep-E))
                close(matched+missing,bulk)
                stats['deletion_checks'] += 1
                if h == 0:
                    sep = sum(energy[i]-energy[mate[i]] > n/4 for i in keep)
                    if max(energy[1:],default=0) <= n*L**6:
                        assert bulk <= n*n/4+(sep+phi-len(high))*n*L**6 + 1e-8
                        stats['upper_checks_when_bounded'] += 1
    return {'limit':limit,'checks':dict(stats), 'arithmetic':'integer phases, floating-point transforms',
            'purpose':'finite checks only. No asymptotic conclusion or U4 submission.'}


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Use Python without -O.')
    result = check()
    record = Path(__file__).with_name('trace-checks.json')
    if record.exists():
        assert json.loads(record.read_text(encoding='utf8')) == result
    print(json.dumps(result,indent=2,sort_keys=True))
