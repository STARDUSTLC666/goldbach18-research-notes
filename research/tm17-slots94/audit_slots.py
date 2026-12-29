#!/usr/bin/env python3
"""Compute first reads from the machine string and compare to Lean samples."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent

def load():
    out = []
    for row in (ROOT / "table.txt").read_text().strip().split("_"):
        assert len(row)==6
        for v in (row[:3],row[3:]):
            out.append((int(v[0]), 1 if v[1]=="R" else -1, 2*(ord(v[2])-65)))
    assert len(out)==34
    return out

def samples(flag):
    lines = (ROOT / "src" / "ShiftSlots.lean").read_text().split(
        "def sample"+str(int(flag))+" :",1)[1].split("\n\n",1)[0]
    pairs = re.findall(r"then \((\d+), (-?\d+)\) else \((\d+), (-?\d+)\)",lines)
    out = [(int(a),int(b)) for c,d,e,f in pairs for a,b in ((e,f),(c,d))]
    assert len(out)==34
    return out

def first(machine, flag):
    reads = [None]*34
    tape = bytearray(768)
    if flag:
        h=300
        tape[288:290] = bytes((1,1))
        s=2*14
    else:
        h=306
        tape[300:311] = bytes((1,1,0,1,0,0,0,1,1,1,0))
        s=2
    want=samples(flag)
    for t in range(11880367):
        assert 150 <= h < 617
        op = s+tape[h]
        if reads[op] is None:
            reads[op]=t
            expected,j=want[op]
            assert t==expected and abs(j)>1
            assert tape[h+j-1]!=tape[h+j+1]
            if all(v is not None for v in reads):
                assert op==8 and h==(378 if flag else 390)
                return reads
        tape[h],d,s=machine[op]
        h+=d
    raise AssertionError("not all operations read")

def main():
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    machine=load()
    a,b=(first(machine,flag) for flag in (False,True))
    print("状态  (3,3)读0  (3,3)读1  双标记读0  双标记读1")
    for i in range(17):
        print(chr(i+65),*(f"{v:9d}" for v in a[2*i:2*i+2]+b[2*i:2*i+2]))
    print("第33槽", sorted(a)[-2], sorted(b)[-2])
    print("第34槽", max(a), max(b))

if __name__=="__main__":
    main()
