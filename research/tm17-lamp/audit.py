"""Independent finite checks of the Lamp16 table and its three free entries."""
from itertools import product
from pathlib import Path

ALPHABET = "ABCDEFGHIJKLMNOP"
FREE = ("A0", "D1", "A1")
CHOICES = ["---"] + ["".join(t) for t in product("01", "LR", ALPHABET)]
rows = Path(__file__).with_name("table.txt").read_text().strip().split("_")
assert len(rows) == 16 and all(len(row) == 6 for row in rows)
table = {s+str(i):row[3*i:3*i+3] for s, row in zip(ALPHABET, rows) for i in range(2)}
assert all(a in CHOICES for a in table.values())
assert [s for s, a in table.items() if a=="---"] == ["E1"]

def step(a, h, ones):
    bit, d, s = a
    if bit == "1":
        ones.add(h)
    else:
        ones.discard(h)
    return s, h + (1 if d == "R" else -1)

# Branch only on the first read of a variable cell. Every unassigned cell
# multiplies the weight of a finished branch by 65.
hits = []
def scan(start, s, t, h, ones, assignments):
    while True:
        if (s == "B" and not any(h+i in ones for i in (-2,-1,0,5))
                and all(h+i in ones for i in range(1,5))):
            hits.append((start,t,tuple(assignments.get(k) for k in FREE)))
            break
        if t==116:
            break
        k = s+str(int(h in ones))
        if k in FREE and k not in assignments:
            return sum(scan(start,s,t,h,ones.copy(),{**assignments,k:c}) for c in CHOICES)
        a = assignments.get(k,table[k])
        if a=="---":
            break
        s,h = step(a,h,ones)
        t += 1
    return len(CHOICES)**(len(FREE)-len(assignments))

count = sum(scan(s,s,0,0,set(),{}) for s in ALPHABET)
assert count==16*65**3 and hits==[("A",116,tuple(table[k] for k in FREE))]
print("Weighted table/start combinations", count, "first hits through t=116", hits)

checkpoints = {
    116: ("B",-2,{-6,-5,-1,0,1,2}),
    248: ("D",0,set(range(-6,1))|{2,3,4})
}
clock=597
for p in range(3,66,2):
    cells=set(range(-10,-4))|set(range(-3,p-2))|set(range(p-1,p+2))
    checkpoints[clock]=("D",p+2,cells)
    clock+=p*p+11*p+36
s,h,ones="A",0,set()
for t in range(max(checkpoints)+1):
    if t in checkpoints:
        assert (s,h,ones)==checkpoints[t],(t,s,h,sorted(ones),checkpoints[t])
        if t<=597:
            print("t",t,"state",s,"head",h,"ones",sorted(ones))
    if t<max(checkpoints):
        s,h = step(table[s+str(int(h in ones))],h,ones)
print("Checked",len(checkpoints)-2,"growth epochs from p=3 to 65, last t",max(checkpoints))
