"""Independent finite checks. Run with python3 audit.py (assertions enabled)."""
from itertools import product

# A B D F G H I K L M N stand for 0 through 10 in this order.
def table(prime):
    rows = ["1RK1RA", "0LM0RB", "---1RA" if prime else "1RK---",
            "0RF1LM", "0LG0LH", "1LH1LI", "0RA1RL", "1RN0RD", "1RF0RL",
            "1LG1RB", "0RN0RB"]
    return {s: (row[:3], row[3:]) for s, row in zip("ABDFGHIKLMN", rows)}


def simulate(prime, values):
    tab = table(prime)
    marks = set()
    end = -1
    for n in values:
        end += n + 1
        marks.add(end)
    x, state = 0, "A"
    for t in range(2_000_000):
        if state == "N" and x > end and not any(k >= x for k in marks):
            # N over the empty right ray writes 0 and moves right in N.
            return None
        op = tab[state][x in marks]
        if op == "---":
            return t
        (marks.add if op[0] == "1" else marks.discard)(x)
        x += 1 if op[1] == "R" else -1
        state = op[2]
    raise RuntimeError((prime, values))


def arithmetic(prime, values):
    t = a = 0
    for n in values:
        total = n + a
        t += n + 1
        for d in range(n-1, 0, -1):
            length = total - d - 1
            t += d + 3
            for i in range(length):
                r = i % d
                if r == d - 1:
                    t += 2*(i+d) + 9
                else:
                    t += 2*(i+d-r-1) + 7
            if total % d == 0:
                t += length + 4
                break
            t += total + 2
        a = d - 1
        if (a == 0) == prime:
            return t
        t += a
    return None


def isprime(n):
    return all(n % i for i in range(2, n))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    for prime in (False, True):
        for n in range(2, 41):
            t = simulate(prime, [n])
            assert t == arithmetic(prime, [n]), (prime, n, t, arithmetic(prime, [n]))
            assert (t is not None) == (isprime(n) == prime)
        count = 0
        for k in range(4):
            for ns in product(range(2, 10), repeat=k):
                t = simulate(prime, ns)
                assert t == arithmetic(prime, ns), (prime, ns, t, arithmetic(prime, ns))
                if not prime:
                    assert (t is not None) == any(not isprime(n) for n in ns)
                count += 1
        print(f"prime={prime}  single=2..40  lists={count}  [4,3]={simulate(prime,[4,3])}")
    print("all checks passed")
