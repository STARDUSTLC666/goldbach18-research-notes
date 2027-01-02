"""Independent absolute-coordinate simulation, using no enumeration or Lean API."""
from pathlib import Path
from itertools import product
from math import isqrt
import re
root = Path(__file__).resolve().parent
names = "ABCDEFGHIJKLMNOP"
base = (root / "table0.txt").read_text().strip()
controls = "ACN"
intervals = [(0, 72), (350, 398), (880, 896), (1207, 1234), (1376, 1434)]
source = (root / "src/InferRules.lean").read_text(encoding="utf8")
packed = int(re.search(r"def word : ℕ := (\d+)", source)[1])
data = (root / "src/Sample11.lean").read_text(encoding="utf8")
partial = int(re.search(r"⟨1434,(\d+),", data)[1])
actions = int(re.search(r"actions : ℕ := (\d+)", data)[1])
assert sum(b-a for a,b in intervals) == 221

def decode(code):
    if code == 64:
        return "---"
    return str(code >> 5) + ("R" if code & 16 else "L") + names[code % 16]

def table(x,y):
    raw = [decode((packed >> (7*i)) % 128) for i in range(32)]
    assert "_".join(raw[j]+raw[j+1] for j in range(0,32,2)) == base
    raw[6], raw[24] = "0R"+x, "0R"+y
    return tuple(None if a=="---" else (int(a[0]),1 if a[1]=="R" else -1,names.index(a[2])) for a in raw)

def prime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))

def check_row(m,n,x,y):
    p = next((p for p in range(n-2,1,-1) if prime(p) and prime(n-p)), None)
    s = h = 0
    marks = {n-4,n-2}
    for t in range(5_000_000):
        b = int(h in marks)
        op = m[2*s+b]
        if n==11:
            digit = 8 if op is None else 4*b + 2*(op[1]>0) + op[0]
            if t==1433:
                assert not b and op is None
            else:
                assert t<1433 and ((actions >> (4*t)) & 15) == digit
            keep = any(a<=t<z for a,z in intervals)
            assert (partial >> (4*t)) & 15 == (digit if keep else 9)
        if p is not None and s==3 and not b and (h+1) not in marks:
            q=n-p
            result=set(range(-n-2,-q-3)) | set(range(-q-2,-3))
            # D0 moves one position right without changing any mark.
            assert {i-h-1 for i in marks}==result
            kind = 'stop' if x=='N' else 'delay2' if x=='C' and y=='N' else 'cycle' if x==y=='C' else 'drift'
            target = t+1
            hh, ss, before = h+1, names.index(x), marks.copy()
            for u in range(12):
                a=m[2*ss+int(hh in before)]
                if a is None:
                    assert (kind,u) in [('stop',0),('delay2',2)]
                    break
                bit,d,ss=a
                (before.add if bit else before.discard)(hh)
                hh+=d
                if u==1 and kind=='cycle':
                    assert (ss,hh,before)==(2,h+1,marks)
                    break
            else:
                assert kind=='drift' and ss==0 and hh>max(before)
            return target,kind
        if op is None:
            assert p is None and s==13 and {i-h for i in marks}==set(range(2,n))
            return t,'exhaust'
        w,d,s=op
        (marks.add if w else marks.discard)(h)
        h+=d
    raise RuntimeError((x,y,n))

def blank(m,start):
    s,h,marks,seen = start,0,set(),set()
    for t in range(22):
        assert len(marks)<=1 or max(marks)<h
        frame = s,tuple(sorted(i-h for i in marks))
        if frame in seen:
            return 'cycle'
        if s in (0,5,9) and all(i<h for i in marks):
            return 'drift'
        seen.add(frame)
        a=m[2*s+int(h in marks)]
        if a is None:
            assert t<=3
            return t
        w,d,s=a
        (marks.add if w else marks.discard)(h)
        h+=d
    raise RuntimeError(start)

rows = list(range(4,33))+[62,98]
clock = {}
total = 0
for x,y in product(controls,repeat=2):
    m=table(x,y)
    results = [blank(m,i) for i in range(16)]
    stops = {names[i]:t for i,t in enumerate(results) if isinstance(t,int)}
    for n in rows:
        tick,kind=check_row(m,n,x,y)
        assert clock.setdefault(n,tick)==tick
        if n==10: mode=kind
        total+=1
    print(f"D0=0R{x} M0=0R{y} success={mode} blank_halts={stops}",flush=True)
assert clock[11]==1433 and clock[98]==3406842
print(f"{total} prewritten runs, 144 blank starts. 220 ordinary observations plus one missing command.")
print("Shared exit times", {i:clock[i] for i in (4,10,11,62,98)})
