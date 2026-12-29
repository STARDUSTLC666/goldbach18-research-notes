"""Finite local tape semantics, implemented independently with bit masks.
The exhaustive tree branches only on the first unknown action. Runs that
leave the four permitted cells fail unless that final step hits the target.
Repeated full configurations disprove reachability by determinism.
"""
from collections import Counter
from itertools import product

states = "ABCDEFGHIJKLMNPQ"
actions = ["---"] + ["".join(a) for a in product("01","LR",states)]
slots = ("E0","J0","J1","Q1")

def known(v,r):
    rows = dict(zip(states, (
        "0RK1RA","0LC1RB","1LF1LG","0RB1LP","???0RP",
        "1RF1LM","0LH0LG","1LI1LH","0RA0RL","??????",
        "0RN0RD","0RF1RL","0RB1LG","1RN1RB","1LQ1RP","0LE???"),
        strict=True))
    if not r:
        rows.update(A="1RA0RK",G="1LH0LG",H="0LI0LH",L="1RL0RF")
    if v:
        rows.update(C="1LF0LG",F="1LM1RF",G=rows["G"][:3]+"1LG",
                    K="0RD0RN",M="0RB0LG",N="1RB1RN")
    return {s+str(b):op for s,row in rows.items() for b in range(2)
            if (op:=row[3*b:3*b+3])!="???"}

def query(table, inner):
    head, word, s = 1, 8+inner, "E"
    target = (0,10,"Q") if inner else (4,0,"P")
    seen = set()
    while True:
        current = (head,word,s)
        if current == target:
            return True,len(seen)
        if not (0<=head<4) or current in seen:
            return False,len(seen)
        seen.add(current)
        key = s+str((word >> head) & 1)
        if key not in table:
            return key,len(seen)
        action = table[key]
        if action == "---":
            return False,len(seen)
        w,d,s = action
        word = (word & ~(1<<head)) | (int(w)<<head)
        head += (1 if d=="R" else -1)

def examine(t,c,patterns,keys):
    a,n = query(t,False)
    if a is True:
        a,m = query(t,True)
        if a is True:
            c["accepted"] += 65**sum(k not in t for k in keys)
            assert all(k in t and t[k]!="---" for k in ["E0","J0","J1"])
            if t.get("Q1") in (None,"---"):
                c["onlyQ1missing"] += 1
            if all(t.get(k)!="---" for k in keys):
                c["allDefined"] += 64**sum(k not in t for k in keys)
            patterns[tuple(t.get(k,"???") for k in keys)+(n,m)] += 1
            return
    if a is False:
        c["rejected"] += 65**sum(k not in t for k in keys)
        return
    assert a in keys
    for op in actions:
        t[a] = op
        examine(t,c,patterns,keys)
    t.pop(a)

def main(relax):
    keys = slots + (("P1",) if relax else ())
    print("Editable entries", *keys)
    totals = Counter()
    for v,r in product(range(2),repeat=2):
        c,patterns = Counter(),Counter()
        t = known(v,r)
        assert len(t)==28
        if relax:
            t.pop("P1")
        base = dict(t,E0="0LJ",J0="0RJ",J1="0RP",Q1="0LB",P1="1RP")
        assert query(base,False)==(True,5) and query(base,True)==(True,3)
        examine(t,c,patterns,keys)
        assert c["accepted"]+c["rejected"]==65**len(keys)
        print("v =",v," r =",r," partitions =",len(patterns),dict(c))
        assert c["accepted"] == (4234 if relax else 65)
        assert c["allDefined"] == (4105 if relax else 64)
        for item in patterns:
            print(" ",*item)
        totals.update(c)
    print("Total choices =",4*65**len(keys),dict(totals))
if __name__=="__main__":
    main(False)
    main(True)
