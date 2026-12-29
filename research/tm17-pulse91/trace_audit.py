"""Independent coordinate-level check of the sharp 43/44 prefix bound."""
from itertools import combinations
from pathlib import Path

pulse = Path("relay.txt").read_text().strip().split("_")
short = [f"1R{chr(66+i)}" for i in range(11)] + [
    "0RM", "1LM", "0LO", "0RO", "0LQ", "1LN"]
second = {0:"1RB",1:"1LC",2:"1RP",12:"0LN",13:"1LN",14:"1RA",15:"0RP"}
short = [z+second.get(i, "---") for i,z in enumerate(short)]


def trace(table, redirect=False):
    marks = set()
    q = "A"
    head = 0
    for i in range(44):
        b = int(head in marks)
        ins = table[ord(q)-65][3*b:3*b+3]
        assert ins != "---"
        yield b, ins[:2]
        (marks.add if ins[0]=="1" else marks.discard)(head)
        head += 1 if ins[1]=="R" else -1
        q = "D" if redirect and i==10 else ins[2]


a = list(trace(pulse, True))
b = list(trace(short))
assert a[:43]==b[:43] and a[43]!=b[43]
print("17-state example", "_".join(short))
print("44th read and action on reference and fixed table", a[43], b[43])
times = list(range(11)) + [11,26,12,41,25,40,42]
delays = []
for i,j in combinations(times,2):
    for t in range(44-max(i,j)):
        assert a[i+t][0]==a[j+t][0]
        if a[i+t][1]!=a[j+t][1]:
            delays.append(t+1)
            break
    else:
        raise AssertionError((i,j))
assert len(delays)==153 and max(delays)<=12
print("Pairwise incompatible positions", times)
print("Distinct comparisons", len(delays), "maximum observations", max(delays))
