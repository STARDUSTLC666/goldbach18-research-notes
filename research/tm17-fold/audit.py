"""Raw execution on a fixed absolute integer tape. Finite cross-check only."""
from itertools import combinations
from pathlib import Path
import re

src = Path("src")
label = Path("label.txt").read_text().strip()
table = label.split("_")
assert len(table) == 17 and all(len(row) == 6 for row in table)
moves = [(int(w == "true"), 1 if r == "true" else -1, int(u))
         for w, r, u in re.findall(r"some \((true|false),(true|false),(\d+)\)",
                                   (src / "Fold17.lean").read_text().split("def label")[0])]
assert len(moves) == 34
assert label == "_".join("".join(str(w) + ("R" if d == 1 else "L") + chr(65+s)
                                  for w,d,s in moves[2*i:2*i+2]) for i in range(17))
packed = {k:int(v,16) for k,v in re.findall(r"def (\w+)Bits : ℕ := 0x([0-9a-f]+)",
                                          (src / "FoldData.lean").read_text())}
assert len(packed) == 6
expected = [(3,3), (95,3), (89,9), (83,15), (79,19), (97,3)]
print("17 states, 34 transitions match Lean")
print("steps    head     p     q")
first = {}
seen = []
s = h = 0
tape = set()
for i in range(40_000_000):
    bit = int(h in tape)
    w,d,v = moves[2*s+bit]
    if i <= 1541:
        first.setdefault((s,bit), i)
        seen.append((bit,w,d))
        left = sum(1<<(h-x-1) for x in tape if x<h)
        right = sum(1<<(x-h) for x in tape if x>=h)
        for k,y,width in [("state",s,5),("read",bit,1),("write",w,1),("dir",int(d==1),1),
                          ("left",left,14),("right",right,17)]:
            assert (packed[k] >> (i*width)) % (1<<width) == y
    if s == 1 and not bit:
        p,q = expected[0]
        if len(tape)==q+2 and h-p in tape and h-p-1 in tape and all(
                h+j in tape for j in range(1,q+1)):
            print(f"{i:8d} {h:5d} {p:5d} {q:5d}")
            if (p,q)==(3,3):
                assert i==58
            expected.pop(0)
            if not expected: break
    if w: tape.add(h)
    else: tape.discard(h)
    s = v
    h += d
assert not expected
assert len(first)==34 and first[3,1]==max(first.values())==1024
visits = sum(t<<(11*(2*a+b)) for (a,b),t in first.items())
assert f"0x{visits:x}" in (src/"Prune17.lean").read_text()
print("First visits, t=0 is the first instruction")
print(" ".join(f"{chr(65+a)}{b}={t}" for (a,b),t in sorted(first.items())))
anchors = [204,194,18,1024,17,159,23,24,188,52,146,189,193,147,1535,43,4]
depths = []
for i,j in combinations(anchors,2):
    for k in range(6):
        assert max(i,j)+k < 1541 and seen[i+k][0] == seen[j+k][0]
        if seen[i+k][1:] != seen[j+k][1:]:
            depths.append(k+1)
            break
assert len(depths)==136
print("17 distinct anchors, 136 incompatible pairs, maximum lookahead",max(depths))
