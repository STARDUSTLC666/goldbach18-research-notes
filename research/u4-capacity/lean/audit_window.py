"""Small, exact tests for auxiliary targets, quadratic weights and finite averaging."""
from fractions import Fraction as F
from pathlib import Path
from math import prod
import json
import sys

import audit_marked as marked
import audit_sieve as old


def check(n, z):
    primes = [p for p in range(2, z + 1) if old.prime(p)]
    choices = [p for p in primes if n % p]
    base = set(primes) - set(choices)
    period = prod(primes)
    masks = list(map(set, marked.powerset(choices)))
    vectors = [dict.fromkeys(choices, t) for t in (F(0), F(1, 3), F(1, 2), F(1))]
    vectors.append({p: F(p - 2, p) for p in choices})
    factors = [{p for p in choices if (n - d) % p == 0} for d in range(period)]
    good = [d for d in range(period) if all(d % p != 0 for p in primes)]
    count, multi = 0, 0
    for mask in masks:
        b = base | mask
        aux = n * prod(b)**prod(p - 1 for p in set(primes) - b)
        assert aux >= n and aux % 2 == 0
        assert all(aux % p == (0 if p in b else n % p) for p in primes)
        row = old.check(aux, z, False)
        w = list(map(F, row['coeff']))
        energy = F(0)
        for d in range(period):
            active = [i for i, val in enumerate(w, 1) if val and d*(aux-d) % i == 0]
            assert all(d*(n-d) % i == 0 for i in active)
            square = sum(w[i-1] for i in active)**2
            energy += square
            if d in good and factors[d] <= mask:
                assert active == [1] and square == 1
                count += 1
                multi += len(factors[d]) >= 2
        assert energy == period / F(row['G'])
    for f in vectors:
        prob = [prod((f[p] if p in mask else 1-f[p] for p in choices), start=F(1))
                for mask in masks]
        assert sum(prob) == 1
        expected = sum(w * prod(F(p, p-1) for p in mask) for mask, w in zip(masks, prob))
        assert expected == prod(1+f[p]/(p-1) for p in choices)
        lhs = sum(prod(f[p] for p in factors[d]) for d in good)
        rhs = sum(w * sum(factors[d] <= mask for d in good)
                  for mask, w in zip(masks, prob))
        assert lhs == rhs
    return dict(N=str(n), manual_z=z, masks=len(masks), period=period,
                positions=len(masks)*period, covered=count, multiple_factors=multi,
                weight_vectors=len(vectors))


def run():
    if not __debug__:
        raise SystemExit("Run without -O")
    data = [check(n, z) for z in (1, 2, 3, 5, 7, 8, 10, 11)
            for n in (128, 210, 2*z**32)]
    assert sum(c['multiple_factors'] for c in data) > 0
    output = Path(__file__).with_name('window-checks.json')
    if '--write' in sys.argv:
        output.write_text(json.dumps(data, indent=2)+'\n')
    assert json.loads(output.read_text()) == data
    marked.run()
    print(f"Checked {len(data)} auxiliary-target cases with exact rational arithmetic.")
    print({key: sum(c[key] for c in data)
           for key in ('masks','positions','covered','multiple_factors','weight_vectors')})


if __name__ == '__main__':
    run()
