"""Absolute head positions. The 60-step experiment is a cross-check only."""
from itertools import product

STATES = "ABDEFGHIJKLMNOPQ"
def make(v, r, d):
    table = dict(zip(
        STATES,
        ("0RK1RA", "0LM1RB", d + "1LP", "0LJ0RP", "1RF1LM",
         "0LH0LG", "1LI1LH", "0RA0RL", "0RJ0RP", "0RN0RD",
         "0RF1RL", "0RB1LG", "1RN1RB", "---1RB", "1LQ1RP", "0LE0LO"),
        strict=True))
    if not r:
        table.update(A="1RA0RK", G="1LH0LG", H="0LI0LH", L="1RL0RF")
    if v:
        table.update(F="1LM1RF", K="0RD0RN", M="0RB0LG", N="1RB1RN",
                     G=table["G"][:3]+"1LG")
    return table

def walk(table, ones, steps):
    ones = set(ones)
    state, head = "D", 0
    for t in range(steps+1):
        offset = 3 * (head in ones)
        item = table[state][offset:offset+3]
        yield t, state, head, ones, item
        if item == "---":
            return
        (ones.add if item[0] == "1" else ones.discard)(head)
        head += 1 if item[1] == "R" else -1
        state = item[2]

def launch(table):
    for t,s,h,w,_ in walk(table, [-6,-5,-4,-3,1,2], 60):
        if s == "B" and h not in w:
            if h+1 not in w and [int(h-i in w) for i in range(1,7)] == [1,1,0,0,0,1]:
                return t
            break
    return None

def main():
    count = 0
    actions = ["---"] + ["".join(a) for a in product("01", "LR", STATES)]
    for v,r in product(range(2),repeat=2):
        passed = {}
        for d in actions:
            m = make(v,r,d)
            elapsed = launch(m)
            if elapsed is None:
                continue
            passed[d] = elapsed
            for t,s,h,w,op in walk(m, [-9,-8,-7,-6,-4,-3], 60):
                assert not(s == "B" and h not in w and h-1 in w)
        expected = {"0RB":3,"0RO":3}
        if not v:
            expected.update({"0RF":5,"0RN":3})
            if r:
                expected["0LA"] = 5
        assert expected == passed
        print("v =",v," r =",r," D0 and first visit times =",passed)
        count += len(passed)
    assert count == 13
    print("Checked",4*len(actions),"tables,",count,"first entries. No ordinary B0 on the second input through step 60.")
if __name__ == "__main__":
    main()
