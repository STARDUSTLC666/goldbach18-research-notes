#!/usr/bin/env python3
"""逐步模拟，使用绝对坐标，独立于 Lean 的纸带表示。"""
from pathlib import Path
from math import isqrt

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


def main():
    if not __debug__:
        raise RuntimeError("请使用启用了 assert 的 Python")
    machine = load("table")
    assert len(machine)==34
    assert machine["Q",False] == ("D",1,True)
    entries = [357623,363134,380089,384636,391263,394966,
               402313,405284,416689,419032,422355,424166,
               436243,437610,447711,448714,450071,450782]
    pts = {9853:(14,2,False),10564:(13,3,False),12267:(13,3,True),
           471293:(13,31,True)}
    for i,t in enumerate(entries):
        pts[t] = (30-i,14+i,False)
    left = right = success = 0
    for t,s,h,w in run(machine,"A",0,[],471293):
        if t not in pts:
            continue
        p,q,tag = pts[t]
        mark = p+q+4
        assert w == field(p,q) | ({mark} if tag else set())
        if tag:
            assert prime(p) and prime(q)
            assert (s,h)==("E",mark-1)
            print(t,p,q,"右端写入 1")
            continue
        assert (s,h)==("P",p-1)
        if prime(p) and prime(q):
            reason = "两者皆素"
            success += int(p+q==44)
        elif prime(p):
            reason = "右合数"
            right += int(p+q==44)
        else:
            reason = "左合数"
            left += int(p+q==44)
        print(t,p,q,reason)
    assert (left,right,success)==(13,4,1)
    assert t==471293
    assert prime(41) and prime(3)
    print("第 44 行这段搜索有 13 次左合数回退、4 次右合数回退、1 次成功")
    print("从 (30,14) 开始的区间未覆盖 41+3")

if __name__ == "__main__":
    main()
