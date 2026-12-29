"""Finite cross-check using absolute positions and integer bit masks."""
from itertools import product, combinations
from pathlib import Path
import re

names = "ABCDEFGHIJKLMNOPQ"
official = (1, 0, 0, 1, 0, 1)
hard = (0, 1, 0, 0, 1, 1)


def family(x, z, w, r, v, u):
    rows = {
        "D": ("0RB", "1LP"), "E": ("0LJ", "0RP"), "J": ("0RJ", "0RP"),
        "O": ("---", "1RB"), "P": ("1LQ", "1RP"), "Q": ("0LE", "0LO"),
    }

    def pair(s, b, pos, neg):
        rows[s] = (neg, pos) if b else (pos, neg)

    pair("I", x, f"{z}RL", f"{1-x}RA")
    pair("L", r, f"{1-z}RL", f"{w}RF")
    pair("F", v, f"{1-w}RF", f"{u}LM")
    pair("M", w, f"{w}RB", f"{1-v}LG")
    pair("B", u, f"{1-w}RB", f"{1-u}LC")
    pair("C", w, "1LF", f"{1-v}LG")
    pair("G", w, f"{1-r}LH", f"{v}LG")
    pair("H", z, f"{r}LI", f"{r}LH")
    pair("A", r, f"{x}RA", f"{z}RK")
    pair("K", v, f"{w}RN", "0RD")
    pair("N", v, f"{1-w}RN", f"{1-w}RB")
    return rows


def trace(rows, s, mask, depth):
    # The five low bits stand for positions -2,-1,0,1,2.
    head = 2
    actions = []
    for _ in range(depth):
        a = rows[s][(mask >> head) & 1]
        if a == "---":
            break
        actions.append(a[:2])
        if a[0] == "1":
            mask |= 1 << head
        else:
            mask &= ~(1 << head)
        head += 1 if a[1] == "R" else -1
        s = a[2]
    return tuple(actions)


def show(t):
    return ".".join(t) or "halt"


def size(rows, a, b, depth):
    return len({(trace(rows, s, a, depth), trace(rows, s, b, depth)) for s in names})



def core_aliases(rows, w, v):
    # Remove every non-core constraint, then try pairwise identifications.
    keys = "ABCFGHIKLMN"
    edges = {(s, b): rows[s][b] for s in keys for b in range(2)}
    del edges["C", w]
    del edges["K", 1-v]
    assert len(edges) == 20

    def match(a, b):
        classes = {i: i for i in keys}
        work = [(a, b)]
        while work:
            x, y = work.pop()
            if classes[x] == classes[y]:
                continue
            k, l = classes[x], classes[y]
            classes = {i: k if z == l else z for i, z in classes.items()}
            chosen = {}
            for (s, r), cmd in edges.items():
                prev = chosen.setdefault((classes[s], r), cmd)
                if prev[:2] != cmd[:2]:
                    return False
                if classes[prev[2]] != classes[cmd[2]]:
                    work.append((prev[2], cmd[2]))
        return True

    return {a+b for a, b in combinations(keys, 2) if match(a, b)}


def main():
    upstream = Path(__file__).parent / "src" / "TmGoldbach17BlankSearch.lean"
    source = upstream.read_text()
    pat = r"^ +\d+ +([A-Q]) +(halt|[01][LR][A-Q]) +([01][LR][A-Q]) *$"
    rows = {s: (a.replace("halt", "---"), b)
            for s, a, b in re.findall(pat, source, flags=re.M)}
    assert rows == family(*official)
    print("Official rows match. State / blank / marked at origin")
    for s in names:
        print(s, show(trace(rows, s, 0, 2)), show(trace(rows, s, 4, 2)))
    assert size(rows, 0, 4, 2) == 17
    neighborhoods = [n << 1 for n in range(8)]
    yes = 0
    for a, b in product(neighborhoods, repeat=2):
        separated = size(rows, a, b, 2) == 17
        assert separated == ((a ^ b) & 12 == 4)
        yes += int(separated)
    print("Official two-step criterion:", yes, "/ 64 ordered pairs separate")
    count = 0
    for bits in product(range(2), repeat=6):
        machine = family(*bits)
        assert size(machine, 6, 8, 3) == 17
        for b in range(2):
            assert any(machine[i][b] == machine[j][b]
                       for i, j in combinations(names, 2))
        w, v = bits[2], bits[4]
        assert core_aliases(machine, w, v) == ({"CM", "CK"} if w == v else {"CM"})
        count += 1
    print("Two fixed three-step tests separate all 17 ports in", count, "variants")
    print("Bare core aliases over all 64 variants: C=M, also C=K iff w=v")
    machine = family(*hard)
    for mask in neighborhoods:
        assert trace(machine, "L", mask, 2) == trace(machine, "J", mask, 2)
    print("Hard variant: two steps cannot separate J and L on any neighborhood")


if __name__ == "__main__":
    main()
