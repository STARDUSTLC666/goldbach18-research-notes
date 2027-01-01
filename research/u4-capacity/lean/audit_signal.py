"""Check the finite projection identities and free-prime rule independently of Lean."""

from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import cmath
import json
import math

from audit_trace import characters, conductor, weights

PRIMES = {n for n,p in enumerate(weights(128)[0]) if p}


@lru_cache(None)
def spectrum(n):
    assert n > 1
    units = [j for j in range(1,n) if math.gcd(j,n) == 1]
    phi = len(units)
    ds = [d for d in range(1,n+1) if n%d == 0]
    roots = [cmath.exp(2j*math.pi*k/phi) for k in range(phi)]
    rows = []
    for c in characters(n, units):
        d = conductor(c,units,ds)
        r = [0j]*n
        for j,k in zip(units,c):
            r[j] = roots[k]
        rows.append((r,d,c[-1] != 0))
    return set(units),rows


def passes(n,D,A):
    # Equal cardinality already handles modulus 1.
    for q in range(2,math.isqrt(n)+1):
        for r,_,_ in spectrum(q)[1]:
            if abs(sum(r[x%q] for x in D)-sum(r[x%q] for x in A)) > math.sqrt(n)+1e-9:
                return False
    return True


def check(n,D,A,stats):
    P = PRIMES & set(range(2,n))
    S = (P-D) | A
    assert D <= P and A <= set(range(2,n))-P and len(A) == len(D)
    assert not any(n-x in S for x in S)
    units,rows = spectrum(n)
    phi = len(units)
    free = {p for p in D if n-p not in P|A}
    pool = {p for p in P & units if n-p not in P}
    delta = lambda x: int(x in D)-int(x in A)
    answers = {}
    def close(a,b):
        assert abs(a-b) < 1e-7,(n,D,A,a,b)
    for odd in (False,True):
        sign = -1 if odd else 1
        bands = {False:[],True:[]}
        for r,d,o in rows:
            if o == odd:
                bands[d*d>n].append((r,sum(r[x] for x in D)-sum(r[x] for x in A)))
        def transform(b,x):
            return 2*sum((r[x].conjugate()*w).real for r,w in bands[b])
        vals = {x:delta(x)+sign*delta(n-x) for x in units}
        high = {x:transform(True,x) for x in units}
        errors = set()
        for x in sorted(units):
            close(high[x]+transform(False,x),phi*vals[x])
            if abs(phi*vals[x]-high[x]) >= phi/2-1e-7:
                errors.add(x)
        for p in pool:
            assert vals[p] == int(p in free)+2*int(odd and n-p in A)
        predicted = {p for p in pool if abs(high[p]-phi)<phi/2-1e-7}
        assert predicted ^ free <= errors | (D-units)
        def mixed(X):
            return 2*sum((sum(r[x] for x in X).conjugate()*w).real for r,w in bands[True])
        for X in (P,pool,units,free&units):
            close(mixed(X),sum(high[x] for x in X & units))
        if not odd:
            assert sum(vals[p] for p in pool) == len(free&units)
        assert abs(len(D)-sum(vals[p] for p in P & units)) <= len(D-free)+len(D-units)
        stats['parity_cases'] += 1
        stats['unit_positions'] += phi
        stats['mixed_sums'] += 4
        stats['free_membership_checks'] += len(pool)
        answers['odd' if odd else 'even'] = {
            'predicted':sorted(predicted),'pool_projection':round(mixed(pool)/phi,8),
            'prime_projection':round(mixed(P)/phi,8),'mistakes':sorted(predicted ^ free)}
    return {'N':n,'D':sorted(D),'A':sorted(A),'free':sorted(free),
            'passes_C_zero':passes(n,D,A),'projections':answers}


def main():
    stats = Counter()
    for n in range(4,17,2):
        P = PRIMES & set(range(2,n))
        for seq in combinations(range(2,n),len(P)):
            S = set(seq)
            stats['candidate_sets'] += 1
            if any(n-x in S for x in S):
                continue
            stats['pair_free_sets'] += 1
            ans = check(n,P-S,S-P,stats)
            stats['passing_C_zero'] += int(ans['passes_C_zero'])
    example = check(128,{5,19,23,31,61},{9,33,35,51,63},Counter())
    assert example['free']==[5,23] and example['passes_C_zero']
    return {'exhaustive_even_4_through_16':dict(stats),'example':example,
            'scope':'Finite identities and error containment. No claim on asymptotic thresholds.'}


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Use Python without -O.')
    result = main()
    record = Path(__file__).with_name('signal-checks.json')
    if record.exists():
        assert json.loads(record.read_text(encoding='utf8')) == result
    print(json.dumps(result,indent=2,sort_keys=True))
