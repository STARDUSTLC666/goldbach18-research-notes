"""Independent finite checks for U4 v23. Uses only the Python standard library."""

from fractions import Fraction as Q
from itertools import combinations, product
import json
from math import exp, isclose, log, prod
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions to run these checks.")


def subsets(s):
    for k in range(len(s) + 1):
        yield from combinations(s, k)


def local(xs, p):
    y = Q(1, p-1)
    obs = [Q(sum(n % p == r for n in xs), len(xs) or 1) for r in range(1, p)]
    raw = [(x-y)/(x+y) for x in obs]
    avg = sum(raw)*y
    centered = [Q(0)] + [w-avg for w in raw]
    energy = sum((x-y)**2/(x+y) for x in obs)
    variation = sum(max(y-x, 0) for x in obs)
    assert sum(centered) == 0 and max(map(abs, centered)) <= 2
    assert sum(w*w*y for w in centered) <= energy
    assert variation**2 <= 2*energy
    if all(n % p for n in xs):
        assert sum(centered[n % p] for n in xs) == len(xs)*energy
    if xs:
        # Total variation on all residues, including the atom of target mass zero.
        assert 2*variation == 1-sum(obs)+sum(abs(x-y) for x in obs)
    return obs, centered, energy, variation


def check_events():
    events = pairs = clips = 0
    for p in (2, 3, 5, 7):
        rows = {xs: local(xs, p) for xs in subsets(range(8))}
        for xs, (obs, _, _, tv) in rows.items():
            for indices in subsets(range(p-1)):
                assert abs(sum(obs[r] for r in indices)-Q(len(indices), p-1)) <= tv
                events += 1
            for ys in subsets(xs):
                _, _, e2, v2 = rows[ys]
                diff = len(xs)-len(ys)
                assert len(xs)*tv <= len(xs)*v2 + diff
                pairs += 1
                for level in (2, 3, 4, 9):
                    if diff*level < len(xs):
                        assert max(tv-Q(1, level), 0)**2 <= 2*e2
                        clips += 1
    return events, pairs, clips


def check_crt():
    primes = (2, 3, 5, 7)
    full = prod(primes)
    surviving = tuple(n for n in range(full) if all(n % p for p in primes))
    samples = [surviving, surviving[:2], surviving[1::3], surviving[4:23],
               tuple(n for n in surviving if n % 7 in (1, 2, 3))]
    density = prod(Q(p-1, p) for p in primes)
    moments = empirical = gates = 0
    for z in (1, 3, 7, 21, 70, 210):
        terms = [j for j in subsets(primes) if prod(j) <= z]
        def sieve(n):
            return sum(prod(Q(1, p)-int(n % p == 0) if p in j else Q(p-1, p)
                            for p in primes) for j in terms)
        linear = [sieve(n) for n in range(full)]
        share = linear[1]
        assert all(linear[n] == share for n in surviving)
        assert sum(x*x for x in linear)/full == density*share
        for xs, B in product(samples, [(3,), (5, 7), primes]):
            signals = {p: local(xs, p) for p in B}
            H = sum(s[2] for s in signals.values())
            g = [sum(signals[p][1][n % p] for p in B) for n in range(full)]
            assert sum(g[n] for n in xs) == len(xs)*H
            for a in (-.5, -.25, 0., .25, .5):
                factors = {p: sum(exp(a*w) for w in signals[p][1][1:])/(p-1) for p in B}
                for p in B:
                    assert 1-1e-12 <= factors[p] <= exp(a*a*signals[p][2])+1e-12
                gate = [prod(exp(a*signals[p][1][n % p]) if n % p else factors[p]
                             for p in B) for n in range(full)]
                assert all(exp(a*g[n]) <= w+1e-11 for n, w in enumerate(gate))
                for power in (2, 4):
                    base = [float(v**power) for v in linear]
                    assert isclose(sum(x*y for x,y in zip(base, gate)),
                                   sum(base)*prod(factors.values()), rel_tol=1e-11)
                    gates += 1
            for k in (2, 4, 8):
                t = min(float(H)/4, k/3)
                a = t/float(H) if H else 0.
                weight = [float(x*x)*(1+a*v/k)**k for x,v in zip(linear,g)]
                assert min(weight) >= 0
                assert sum(weight)/full <= 2*density*share*exp(t/4)+1e-12
                assert sum(x*x for x in weight)/full <= 4*exp(15*sum(1/p for p in primes)
                                                                + 4*a*a*H)+1e-11
                moments += 1
                if share >= Q(1,2):
                    assert len(xs)*exp(t/2) <= 4*sum(weight[n] for n in xs)+1e-11
                    empirical += 1
    return gates, moments, empirical


def check_chains():
    # Exact shortfall values. Select a smallest set in each occupied geometric bin.
    comparisons = 0
    for order in (range(24), reversed(range(24)), [(7*i) % 24 for i in range(24)]):
        start = list(order)
        chain = [start[i:] for i in range(len(start))]
        for delta in (.05, .15, .35, .6):
            bucket = lambda xs: int(log(len(xs))/delta)
            reps = {bucket(xs): xs for xs in chain}
            for p in (2, 3, 5, 7, 11, 13):
                for xs in chain:
                    ys = reps[bucket(xs)]
                    assert set(ys) <= set(xs) and len(xs)-len(ys) <= delta*len(xs)
                    assert local(xs, p)[3] <= local(ys, p)[3]+delta
                    comparisons += 1
    return comparisons


def audit():
    xs = [3*k+1 for k in range(9)] + [3*k+2 for k in range(11)]
    x, _, e, v = local(xs, 3)
    assert x == [Q(9,20), Q(11,20)] and e == Q(2,399) and v == Q(1,20)
    assert all(4*r > Q(1, 2) for r in x)
    events, pairs, clips = check_events()
    gates, moments, empirical = check_crt()
    return {
        "chain_comparisons": check_chains(),
        "clipped_inequalities": clips,
        "crt_gate_identities": gates,
        "crt_polynomial_cases": moments,
        "empirical_lower_bounds": empirical,
        "event_inequalities": events,
        "nested_pairs": pairs,
        "p3_counts_9_11": {"old_thin_fraction": "0", "total_variation": str(v),
                           "triangular_discrimination": str(e)},
        "scope": "Finite diagnostics only. Exact rational counts, floating-point exponentials.",
    }


if __name__ == "__main__":
    output = json.dumps(audit(), indent=2, sort_keys=True) + "\n"
    record = Path(__file__).with_name("balance-checks.json")
    if record.exists():
        assert record.read_text(encoding="utf8") == output
    print(output, end="")
