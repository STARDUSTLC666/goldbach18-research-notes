#!/usr/bin/env python3
"""逐步模拟，使用绝对坐标，独立于 Lean 的纸带表示。"""
from pathlib import Path
from math import isqrt
from itertools import product

ROOT = Path(__file__).resolve().parent

def load(name):
    rows = (ROOT / (name + ".txt")).read_text().strip().split("_")
    res = {}
    for i, word in enumerate(rows):
        assert len(word) == 6
        for j in range(2):
            action = word[j * 3:j * 3 + 3]
            if action == "---":
                continue
            assert action[0] in "01" and action[1] in "LR"
            assert 0 <= ord(action[2]) - 65 < len(rows)
            res[chr(65 + i), bool(j)] = (
                action[2], 1 if action[1] == "R" else -1, action[0] == "1")
    return res

def run(machine, start, here, ones, count):
    tape = set(ones)
    state = start
    for t in range(count + 1):
        yield t, state, here, tape
        a = machine.get((state, here in tape))
        if a is None:
            return
        state, step, value = a
        (tape.add if value else tape.discard)(here)
        here += step

def prime(n):
    return n > 1 and all(n % i for i in range(2, isqrt(n) + 1))

def field(p, q):
    return set(range(p + 1)) | set(range(p + 2, p + q + 3))

def blank(machine):
    points = {
        16099: (20, 2, False),
        17910: (19, 3, False),
        22677: (19, 3, True),
        66199: (34, 2, False),
        74030: (33, 3, False),
        85647: (32, 4, False),
        92250: (31, 5, False),
        111259: (31, 5, True),
        322973: (48, 2, False),
        343880: (47, 3, False),
        406611: (47, 3, True),
    }
    for t, state, h, tape in run(machine, "A", 0, set(), max(points)):
        if t not in points:
            continue
        p, q, signal = points[t]
        mark = p + q + 4
        assert tape == field(p, q) | ({mark} if signal else set())
        if signal:
            assert (state, h) == ("E", mark - 1)
            assert prime(p) and prime(q)
        else:
            assert (state, h) == ("P", p - 1)
        print(t, "外端写 1" if signal else "候选", p, q)
    assert t == max(points)

def observe(machine, p, q):
    end = p + q + 4
    for t, s, i, tape in run(machine, "P", p - 1, field(p, q), 1000000):
        assert -2 <= i <= end
        assert end not in tape
        if (s, i) == ("O", end):
            first = min(x for x in range(p+q+1) if x not in tape) - 1
            assert tape == field(first, p + q - first)
            return t, first
        if (s, i) == ("Q", 2) and i not in tape:
            assert tape == field(1, p + q - 1)
            return t, None
    raise AssertionError((p, q, t))

def verify_first(machine, p, q):
    end = p + q + 4
    good = prime(p) and prime(q)
    target = field(p, q) | {end} if good else field(p-1, q+1)
    for t, s, i, tape in run(machine, "P", p - 1, field(p, q), 50000):
        if good and (s, i) == ("E", end - 1) and tape == target:
            return
        if not good and (s, i) == ("P", p - 2) and tape == target:
            return
    raise AssertionError((p, q, t))

def main():
    if not __debug__:
        raise RuntimeError("请使用启用了 assert 的 Python")
    short, stop, start = map(load, ("short", "stop", "table"))
    assert (len(short),len(stop),len(start)) == (32,33,34)
    assert {k:v for k,v in start.items() if k != ("Q",False)} == stop
    assert start["Q",True] == start["B",True]
    assert {k:("B" if v[0] == "Q" else v[0], *v[1:])
            for k,v in stop.items() if k[0] != "Q"} == short
    blank(start)
    for p,q in product(range(2,15), repeat=2):
        for machine in (short, stop, start):
            verify_first(machine,p,q)
    print("三表各通过 169 组首轮动作检查")
    for n in range(4,39):
        expected = next((i for i in range(n-2, 1, -1)
                         if prime(i) and prime(n-i)), None)
        steps, hit = observe(stop, n-2, 2)
        assert expected == hit
        if hit is None:
            assert next(reversed([(t,s,h) for t,s,h,w in
                run(stop,"P",n-3,field(n-2,2), steps+1)])) == (steps,"Q",2)
    print("第 4 至 38 行均通过首事件检查，包含奇数行")
    for t,s,h,w in run(stop,"A",0,[],13):
        pass
    assert (t,s,h,h in w) == (12,"Q",2,False)
    for t,s,h,w in run(stop,"P",3,field(4,2),215):
        pass
    assert (t,s,h,h in w) == (213,"Q",2,False)
    print("缺省 Q0 版在空带时刻 12、在第 6 行时刻 213 确实停机")

if __name__ == "__main__":
    main()
