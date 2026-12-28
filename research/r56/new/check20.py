#!/usr/bin/env python3
"""Independent, finite replay of R52 board20 for R56 crossing-sequence tests.

Run with Python 3.9+ and compare stdout to check20.txt. No libraries beyond the
standard library. No Lean output, arithmetic oracle or precomputed trajectory
is read. A step-budget exception is a failed test, never a reachability claim.
"""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path
import re

HOME = Path(__file__).resolve().parent
TAPES = (HOME / "../base/Construct52.lean",)
O = 14
K = 20
BUDGET = 100_000_000


def check(ok, *context):
    if not ok:
        raise AssertionError(context)


def table():
    source = next(path for path in TAPES if path.is_file())
    data = source.read_bytes()
    body = data.decode("utf-8").split("def board20 : Machine 20 :=", 1)[1]
    body = body.split("def ctl20", 1)[0]
    op = r"(none|some\s*\((?:true|false),(?:true|false),\d+\))"
    row = re.compile(r"\|\s*(\d+|_)\s*=>\s*\(" + op + "," + op + r"\)")

    def read(token):
        if token == "none":
            return None
        write, right, next_state = token.split("(")[1][:-1].split(",")
        check(0 <= int(next_state) < K, "invalid state", token)
        return write == "true", 1 if right == "true" else -1, int(next_state)

    moves = []
    for line in body.splitlines():
        if not line.lstrip().startswith("|"):
            continue
        state, a, b = row.fullmatch(line.split("--")[0].strip()).groups()
        check(state == (str(len(moves)) if len(moves) < K - 1 else "_"), line)
        moves.append((read(a), read(b)))
    check(len(moves) == K and moves[18][0] is None, "wrong table", moves)
    print("base/Construct52.lean sha256", sha256(data).hexdigest())
    return moves


def pair(p, q, head=0):
    # Config is in head-relative coordinates. Keep all 1s on the absolute tape.
    return set(range(head, head+p+1)) | set(range(head+p+2, head+p+q+3))


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def path(moves, p, q):
    """Record states immediately *after* crossing i-1 | i in chronological order."""
    state, head, ones = O, 0, pair(p, q)
    logs = defaultdict(bytearray)
    for t in range(1, BUDGET+1):
        move = moves[state][head in ones]
        if move is None:
            raise RuntimeError(("halt before pair", p, q, t, state, head))
        bit, delta, state = move
        if bit:
            ones.add(head)
        else:
            ones.discard(head)
        edge = head + (delta > 0)
        head += delta
        logs[edge].append(state)
        # Find the first legal pair without knowing the predicted outcome.
        if state == O and head in ones and min(ones) == head:
            a = 0
            while head+a+1 in ones:
                a += 1
            b = len(ones)-2-a
            if a >= 1 and b >= 2 and ones == pair(a, b, head):
                check(sum(map(len, logs.values())) == t, "missing crossings", p, q)
                return t, head, a, b, {i: bytes(w) for i, w in logs.items()}
    raise RuntimeError(("unresolved within budget", p, q))


def index(h, a, b, i):
    return 0 if i <= h else 1 if i <= h+a+1 else 2 if i <= h+a+b+3 else 3


def color4(h, p, a, b, i):
    return max(0, index(h, a, b, i) - index(h, a, b, 1)) + int(i > p+1)



def deficit(m):
    return sum((m-ell) * K**ell for ell in range(m))


def bound(D, R):
    """Maximize D*m - R*deficit(m) exactly over m>=0.

    Its forward difference is D - R*(1+K+...+K**m), strictly decreasing.
    """
    m = 0
    while D > R * sum(K**z for z in range(m+1)):
        m += 1
    return D*m - R*deficit(m), m


def rise(p, q, hit, totals):
    n, head, r, s, L = hit
    D = p+q+3
    check(p+q < r+s, "not a rise", p, q, r, s)
    keys, words, colors = set(), Counter(), Counter()
    charge = 0
    for i in range(1, D+1):
        w = L.get(i, b"")
        color = color4(head, p, r, s, i)
        check(0 <= color < 4 and (color, w) not in keys, "color4", p, q, i)
        keys.add((color, w))
        colors[color] += 1
        words[w] += 1
        charge += len(w)
    check(len(keys) == D and charge <= n and max(words.values()) <= 4,
          "keys", p, q)
    floor, m = bound(D, 4)
    check(floor <= charge, "all_steps", p, q, n, charge, floor)
    t = 0
    while K**(t+1) <= D:
        t += 1
    check(4*D*t+t+1 <= 4*n+D, "scaled k=20 b=4", p, q)
    totals["paths"] += 1
    totals["edges"] += D
    totals["charge"] += charge
    totals["steps"] += n
    totals["largest multiplicity"] = max(totals["largest multiplicity"], *words.values())
    totals["most colors"] = max(totals["most colors"], len(colors))
    return D, [colors[i] for i in range(4)], charge, m, floor


def ordinary(p, q, hit, totals):
    n, head, a, b, L = hit
    check(p+q == a+b and 1 <= a < p, "not ordinary", p, q, a, b)
    skipped = [r for r in range(a+1, p+1) if prime(r)]
    groups = defaultdict(list)
    for i in range(p+2, p+q+4):
        groups[index(head, a, b, i), L.get(i, b"")].append(i)
    repeats = 0
    for (zone, word), indices in groups.items():
        for i, j in combinations(indices, 2):
            repeats += 1
            check(zone == 2, "Record.family", p, q, i, j, zone)
            for r in skipped:
                totals["gcd checks from repeated words"] += 1
                check(gcd(p+q-r, j-i) > 1, "Family.common", p, q, i, j, r)
    if prime(p):
        # Prime-left descent. Also check Seed56.prime_keys on the shorter
        # boundary set [p+2,p+q+2) with q/minFac(q)+4 colors.
        fac = next(d for d in range(2, q) if q % d == 0)
        keys = set()
        for i in range(p+2, p+q+2):
            zone = index(head, a, b, i)
            color = (0, 1, 3+(i-p-2)//fac, 2)[zone]
            keys.add((color, L.get(i, b"")))
        charge = sum(len(w) for _, w in keys)
        check(len(keys) == q and bound(q, q//fac+4)[0] <= charge <= n,
              "prime_keys", p, q, a, b)
        t = 0
        while K**(t+1) <= fac:
            t += 1
        check(q*t <= 2*n, "half_update", p, q, n)
        if t > 0:
            totals["positive floor(log base 20 of minFac)"] += 1
        totals["prime-left paths"] += 1
    totals["paths"] += 1
    totals["paths skipping primes"] += int(bool(skipped))
    totals["equal zone/word pairs"] += repeats
    totals["pairs with a skipped prime"] += repeats if skipped else 0
    totals["steps"] += n
    totals["gcd checks from repeated words"] += 0
    return repeats


def concatenate(prev, nxt):
    # Re-use an actual segment in coordinates translated by the prior head.
    n, h, _, _, first = prev
    m, dh, a, b, second = nxt
    logs = first.copy()
    for edge, word in second.items():
        logs[h+edge] = logs.get(h+edge, b"") + word
    check(sum(map(len, logs.values())) == n+m, "concatenation")
    return n+m, h+dh, a, b, logs


def falls(saved, p, q, a):
    """Test successive actual pair checkpoints, stopping at the first rise."""
    for r in range(p, a, -1):
        s = p+q-r
        if saved[r, s][2:4] != (r-1, s+1):
            return r, s
    return None


def families(saved):
    # When skipped primes are present but the crossing lists never repeat,
    # do a separate numerical check of arithmetic families of actual descents.
    totals = Counter()
    for p in range(2, 19):
        for q in range(2, 17):
            for a in range(max(1, p-5), p):
                if falls(saved, p, q, a) is not None:
                    continue
                skipped = [r for r in range(a+1, p+1) if prime(r)]
                if not skipped:
                    continue
                for d in range(1, 7):
                    divs = [gcd(p+q-r, d) for r in skipped]
                    good = min(divs) > 1
                    totals["candidate progressions"] += 1
                    totals["individual gcd values"] += len(skipped)
                    totals["multiple skipped primes"] += int(len(skipped) > 1)
                    # Every required (r,s) was simulated directly in the grid.
                    traces = [falls(saved, p, q+d*j, a) for j in range(5)]
                    if good:
                        check(not any(traces), "gcd pass but broken descent", p, q, a, d)
                        totals["gcd pass, all five descend"] += 1
                    elif any(traces):
                        totals["gcd fail, a sampled descent interrupted"] += 1
                    else:
                        totals["gcd fail, no interruption yet"] += 1
                    if (p, q, a, d) in ((7, 6, 4, 2), (7, 6, 4, 3), (5, 9, 4, 3)):
                        print(f"  ({p},{q}) -> ({a},{p+q-a}), d={d}, skipped={skipped}, "
                              f"gcd={divs}, first merge inputs j=0..4: {traces}")
    print("  progression sample:", dict(totals))


def main():
    moves = table()
    saved = {}
    up, down = Counter(), Counter()
    delayed, several = Counter(), Counter()
    extra = [(2, 97), (97, 2), (199, 199), (2, 23**2)]
    print("D=p+q+3, h=final head, n=steps, charge=sum of word lengths on edges 1..D.")
    print("Merge lower=max_m D*m-4*deficit(20,m), checked against charge and n.")
    print("Direct grid 2 <= p,q <= 47, plus", extra)
    for p, q in [(i, j) for i in range(2, 48) for j in range(2, 48)] + extra:
        hit = path(moves, p, q)
        n, h, a, b, L = hit
        if p <= 18 and q <= 44:
            saved[p, q] = hit
        both = prime(p) and prime(q)
        check((a, b) == ((p+q, 2) if both else (p-1, q+1)),
              "incorrect first legal pair", p, q, a, b, n)
        if both:
            D, colors, charge, m, lower = rise(p, q, hit, up)
            if (p, q) in [(2, 2), (2, 3), (5, 17), (47, 47)] + extra:
                print(f"  merge ({p},{q})->({a},{b}) h={h} n={n} D={D} "
                      f"color counts={colors} charge={charge} best m={m} lower={lower}")
        else:
            repeats = ordinary(p, q, hit, down)
            if (p, q) in [(2, 4), (4, 25), (5, 25)] + extra:
                print(f"  update ({p},{q})->({a},{b}) h={h} n={n} "
                      f"right-block equal zone/word pairs={repeats}")
        if (p, q) in [(2, 2), (2, 4)]:
            print("    edge:word (A=0,...,T=19)", " ".join(
                f"{i}:" + "".join(chr(65+z) for z in L.get(i, b""))
                for i in range(1, p+q+4)))
    print("  direct merges:", dict(up))
    print("  direct ordinary:", dict(down))
    print("  total directly simulated steps:", up["steps"] + down["steps"])
    print("Concatenated prefixes starting 2 <= p,q <= 18, 2..6 updates, stop at rise or left=1")
    for p in range(2, 19):
        for q in range(2, 19):
            run = saved[p, q]
            for _ in range(2, 7):
                a, b = run[2:4]
                if a == 1 or a+b != p+q:
                    break
                run = concatenate(run, saved[a, b])
                if run[2]+run[3] > p+q:
                    rise(p, q, run, delayed)
                else:
                    ordinary(p, q, run, several)
    print("  delayed merges:", dict(delayed))
    print("  longer ordinary prefixes:", dict(several))
    print("Separate Family.common test, p=2..18, q=2..16, drop=1..5, d=1..6, j=0..4")
    print("  None means all requested ordinary checkpoints were observed.")
    families(saved)
    print("PASS: finite checks only. Equal words count only within a common terminal zone.")
    print("A sampled interrupted descent does not rule out visiting the target later.")
    print("A finite descent sample does not establish the universal Family hypothesis.")


if __name__ == "__main__":
    main()

