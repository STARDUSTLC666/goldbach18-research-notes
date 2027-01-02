"""Independent simulation of the published tables, transcripts and sharpness examples."""
from collections import Counter
from itertools import product
from math import isqrt
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Run audit.py without -O")
root = Path(__file__).resolve().parent
letters = "ABCDEFGHIJKLMNOP"

def literal(module, name):
    s = (root / "src" / (module+"106.lean")).read_text(encoding="utf8")
    return int(re.search(r"def "+name+r" : ℕ := (\d+)", s)[1])

def parse(path):
    data = (root/path).read_text(encoding="ascii").strip().split("_")
    assert len(data)==16 and all(len(row)==6 for row in data)
    return [None if a=="---" else (int(a[0]), 1 if a[1]=="R" else -1, letters.index(a[2]))
            for row in data for a in (row[:3],row[3:])]

def encode(table):
    return sum((64 if v is None else 32*v[0]+16*(v[1]>0)+v[2]) << (7*j)
               for j,v in enumerate(table))

ref = parse("table0.txt")
quick = parse("quick16.txt")
assert encode(ref)==literal("Gap","pairWord")
assert encode(quick)==literal("Gap","quickWord")

def trace(table, tape, start=0, limit=1434):
    tape = set(tape)
    state, head = start, 0
    seen = []
    for i in range(limit):
        b = int(head in tape)
        seen.append((state,head,b))
        action = table[2*state+b]
        if action is None:
            return seen
        w,d,state = action
        (tape.add if w else tape.discard)(head)
        head += d
    raise AssertionError("expected a true halt")

base = trace(ref,{7,9})
word = [z[0] for z in base]
slots = [2*s+b for s,_,b in base]
assert len(word)==1434 and slots[-1]==26 and set(slots)==set(range(32))
assert set(h for _,h,_ in base)==set(range(-4,11))
assert sum(a << (5*i) for i,a in enumerate(slots))==literal("Schedule","packed")
assert (root/"states.txt").read_text().strip()=="".join(letters[q] for q in word)
print("Reference: 1433 moves, N0 halt, all 32 slots, head interval [-4,10]")

def colored(a,b,rev):
    table = [None]*32
    for j,op in enumerate(ref):
        if op is not None:
            w,d,s = op
            flip = b if j//2 in (1,11) else a
            table[j^flip] = w^(b if j in (12,14,15) else a), (-d if rev else d), s
    return tuple(table)

def check_blank(m,s,a):
    tape, head, seen = set(), 0, set()
    for i in range(51):
        frame = s, tuple(sorted(p-head for p in tape))
        if frame in seen:
            return "cycle"
        seen.add(frame)
        action = m[2*s+int(head in tape)]
        if action is None:
            assert i==0 and s==13 and not a
            return "halt0"
        w,d,target = action
        if s==target and all(d*(z-head)<0 for z in tape):
            return "ray"
        (tape.add if w else tape.discard)(head)
        s, head = target, head+d
    raise AssertionError("unclassified start")

outcomes = Counter()
all_tables = set()
for a,b,rev in product((0,1),repeat=3):
    m = colored(a,b,rev)
    all_tables.add(m)
    sign = -1 if rev else 1
    initial = {i*sign for i in range(-4,11) if (i in (7,9))^a}
    run = trace(m,initial)
    assert [(s,sign*h) for s,h,_ in run]==[(s,h) for s,h,_ in base]
    assert len(initial)==(13 if a else 2)
    outcomes.update(check_blank(m,s,a) for s in range(16))
assert len(all_tables)==8 and outcomes["halt0"]==4 and sum(outcomes.values())==128
print("Eight models with reflected/complemented input. 128 blank starts:",dict(outcomes))

def custom(polarity, writes, directions):
    table = [None]*32
    for j,op in enumerate(ref):
        if op:
            table[j^(polarity>>(j//2)&1)] = writes>>j&1, 2*(directions>>j&1)-1, op[2]
    return table

for m,mask,n,size,net in [
    (custom(63966,3223323264,4093639999),literal("Sharp","fill"),1354,456,1353),
    (custom(38409,1<<7,4227858303),literal("Peak","seedBits"),1424,817,1423)]:
    marks = {i for i in range(n) if mask>>i&1}
    seen = trace(m,marks)
    assert [q for q,_,_ in seen]==word
    assert mask.bit_count()==len(marks)==size and seen[-1][1]==net
    print(f"Sweep: {size} initial ones, net shift {net}, identical state word and true halt")
halt = trace(m,set(),limit=16)
assert len(halt)==16 and halt[-1][0]==13
print("Sharp blank stop:", "".join(letters[q] for q,_,_ in halt), "t=15")

def prime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))

def check_rows(n):
    pair = next((p for p in range(n-2,1,-1) if prime(p) and prime(n-p)),None)
    first, second = colored(0,0,0), colored(0,1,0)
    x,y = {n-4,n-2},{n-4,n-2}
    s,h = 0,0
    for i in range(5_000_000):
        a,b = first[2*s+int(h in x)], second[2*s+int(h in y)]
        if a is None or b is None:
            assert a==b and x==y and pair is None and s==13
            assert {j-h for j in x}==set(range(2,n))
            return i
        assert a[1:]==b[1:]
        if s==3 and h not in x and (h+1) not in x:
            assert x==y and pair is not None and a==b==(0,1,0)
            q = n-pair
            marks = set(range(-n-2,-q-3)) | set(range(-q-2,-3))
            assert {j-h-1 for j in x}==marks
            return i+1
        (x.add if a[0] else x.discard)(h)
        (y.add if b[0] else y.discard)(h)
        h,s = h+a[1],a[2]
    raise AssertionError(n)

times = {n:check_rows(n) for n in [*range(4,43),62,98]}
assert times[11]==1433 and times[98]==3406842
print(f"{len(times)} paired row runs with equal controls and directions; exit times",
      {n:times[n] for n in (4,11,62,98)})
assert all(any(prime(j) and prime(i-j) for j in range(2,i)) for i in range(4,35,2))

def swap(i):
    return {0:13,13:0}.get(i,i)

def renumber(t):
    return [None if not (a:=t[2*swap(s)+b]) else (a[0],a[1],swap(a[2]))
            for s in range(16) for b in [0,1]]

cc = ref.copy()
cc[6] = cc[24] = (0,1,2)
target = renumber(cc)
for k in range(16):
    t = quick.copy()
    t[31] = (0,-1,k)
    flips = [i for i in range(32) if t[i]!=target[i]]
    assert flips==([0,1,4,31] if k else [0,1,4])
print("Distance witnesses: swap A and N, rewrite A0 A1 C0 P1 for every P1=0Lk with k!=A")
print("Simulation complete. Universal exclusions require the Lean proofs.")
