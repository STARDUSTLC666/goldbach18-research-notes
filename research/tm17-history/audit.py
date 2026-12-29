"""Independent finite cross-check. The Lean proofs do not import this file."""
from itertools import product
from pathlib import Path


def read():
    rows = Path(__file__).with_name("table.txt").read_text().strip().split("_")
    assert len(rows) == 17 and all(len(x) == 6 for x in rows)
    return {chr(65+j)+str(b): row[b*3:b*3+3]
            for j, row in enumerate(rows) for b in range(2)}


def observations(table):
    # Simulate from the actual one-mark start using absolute coordinates.
    # Record the pair only if its middle configuration has unequal cells
    # two apart, neither under the head. A finite nonempty set containing
    # a mark off the head always has such a pair at its outer boundary.
    out = {p: set() for p in table}
    cells = {-27}
    s, h, prev, cnt = "O", 0, None, 0
    for t in range(20000000):
        p = s + ("1" if h in cells else "0")
        assert not ((p == "M0" and h+1 not in cells) or
                    (p == "B0" and h-1 not in cells) or
                    (prev == "E1" and p == "M0"))
        w, d, s = table[p]
        if prev is not None and p[1] not in out[prev] and cells - {h}:
            nh = h + (1 if d == "R" else -1)
            if not (p == "E1" and nh not in cells):
                out[prev].add(p[1])
                cnt += 1
                if cnt == 59:
                    print("Observed 59 pairs by step", t+1)
                    return out
        if w == "1":
            cells.add(h)
        else:
            cells.discard(h)
        h += 1 if d == "R" else -1
        prev = p
    raise AssertionError(cnt)


def check(table, obs):
    names = "ABCDEFGHIJKLMNOPQ"
    basis = "A0 N1 C1 K1 O1 F0 G1 H0 H1 J0 A1 L0 F1 N0 D0 P1 J1".split()
    assert all(table[p][-1] == s and len(obs[p]) == 2 for s, p in zip(names, basis))
    link = lambda p, b: table[p][-1]+b

    def agree(p, q, n):
        if not n:
            return True
        for b in obs[p] & obs[q]:
            a, c = link(p, b), link(q, b)
            if table[a][:2] != table[c][:2] or not agree(a, c, n-1):
                return False
        return True

    assert all(i == j or not agree(i, j, 2) for i in basis for j in basis)
    opts = {p: [s for s, j in zip(names, basis) if agree(p, j, 3)] for p in table}
    print("Alternatives before row consistency", {p:v for p,v in opts.items() if len(v)>1})
    choices = []
    for labels in product(*opts.values()):
        f = dict(zip(table, labels))
        act = {p: table[p][:2]+f[p] for p in f}
        if all(act[f[p]+b] == act[link(p,b)] for p in f for b in obs[p]):
            changed = tuple(p+">"+f[p] for p in table if f[p]!=table[p][-1])
            choices.append(changed)
    print("Consistent changes", choices)
    assert set(choices) == {(), ("M0>N",), ("Q0>D",), ("M0>N","Q0>D")}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    source = read()
    check(source, observations(source))
