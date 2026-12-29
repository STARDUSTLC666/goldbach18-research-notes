"""Local rule on all 17*32 windows and finite checks at synthetic last pairs."""
from itertools import product
from check_blank import TM, program


def lit(t):
    return (t.slot() == (12, 0) and t.head + 1 not in t.ones) or (
        t.slot() == (1, 0) and t.head - 1 not in t.ones
    )


def full(t):
    return t.q, tuple(sorted(i - t.head for i in t.ones))


def step(t):
    was = lit(t)
    old = t.slot()
    assert t.move(1)
    pulse = old == (4, 1) and t.slot() == (12, 0)
    assert lit(t) == (was or pulse)
    assert not (was and pulse)
    return pulse


def local():
    count = signals = 0
    for s in range(17):
        for cells in product((0, 1), repeat=5):
            t = TM(s, {i - 2 for i, x in enumerate(cells) if x})
            before = full(t)
            started = lit(t)
            signals += step(t)
            if started:
                assert not step(t)
                assert full(t) == before
            count += 1
    print(count, "five-cell windows checked,", signals, "E1 to M0 windows")


def last(q):
    # This local pair is supplied externally. It need not arise in a full row.
    t = TM(12, {-3, -1} | set(range(1, q + 2)))
    t.head = -1
    for _ in range(100000):
        if step(t):
            break
    else:
        raise AssertionError(q)
    a = t.clock
    x = full(t)
    assert x == (12, (-1, *range(2, q + 4)))
    for _ in range(8):
        assert not step(t)
        assert not step(t)
        assert full(t) == x
    print(f"local (2,{q}): E1 at {a-1}, M0 at {a}, 8 complete returns")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    local()
    for q in (4, 6, 8, 10, 12, 14, 16, 18, 20, 22):
        last(q)
    first = {s: tuple(program[s, b][:2] for b in (0, 1)) for s in range(17)}
    second = {(first[s], *(first[ord(program[s, b][-1])-65] for b in (0, 1))) for s in range(17)}
    assert len(set(first.values())) == 13 and len(second) == 17
    print("State signatures after one and two transition lookups: 13, 17")

