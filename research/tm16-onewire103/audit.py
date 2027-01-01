"""Finite cross-check. Synthetic reports are not actual Goldbach failures."""
from pathlib import Path
import re


ROOT = Path(__file__).parent
QUICK = (
    "1LF1LG_0RK1RB_0LA1RC_0RC1LO_0LJ0RO_1RF1LM_0LH0LG_1LI1LH_"
    "0RB0RL_0RJ0RO_0RN0RD_0RF1RL_0RC1LG_1RN1RC_1LP1RO_0LE0LM"
)
LABEL = (0,2,1,4,3,6,8,10,5,7,12,9,14,11,13,15)
NAME = "ABCDEFGHIJKLMNOP"
def cell(code):
    return int(code[0]), int(code[1]=="R"), NAME.index(code[2])
TABLE = [[cell(row[:3]), cell(row[3:])] for row in QUICK.split("_")]
def translate():
    def code(action):
        w, d, q = action
        return str(w) + "LR"[d] + NAME[LABEL[q]]
    return "_".join("".join(map(code, TABLE[LABEL.index(i)])) for i in range(16))

def check_source():
    src = (ROOT / "src/StreamSim.lean").read_text()
    pairs = re.findall(
        r"\| (\d+|_) => if b then \((true|false), (true|false), (\d+)\)"
        r" else \((true|false), (true|false), (\d+)\)", src)
    def cvt(parts):
        return int(parts[0]=="true"), int(parts[1]=="true"), int(parts[2])
    assert len(pairs)==16
    for i,p in enumerate(pairs):
        assert p[0]==str(i) or (i==15 and p[0]=="_")
        assert TABLE[i] == [cvt(p[4:]),cvt(p[1:4])]
    text = (ROOT / "src/OneWire.lean").read_text().split("def label",1)[1].split("def back",1)[0]
    assert tuple(map(int,re.findall(r"=> (\d+)",text)))==LABEL
    print("Original and relabelled tables")
    print(QUICK)
    print(translate())

def run(q, marks, steps):
    h=0
    tape=set(marks)
    streams=[[] for _ in range(5)]
    for t in range(steps):
        b=int(h in tape)
        w,d,target=TABLE[q][b]
        edge=int((q,b) not in {(0,1),(12,0),(15,1)})
        for s,bit in zip(streams,(b,w,d,LABEL[q]%2,edge)):
            s.append(str(bit))
        (tape.add if w else tape.discard)(h)
        h+=(1 if d else -1)
        q=target
    return ["".join(s) for s in streams]

def main():
    check_source()
    markers=("00001100","0001100","11001001","101","00")
    shift=(0,6,4,1,1)
    blank=run(0,[],120000)
    for z,m in zip(blank,markers):
        assert m not in z
    print("Blank prefix agrees on 120000 steps.")
    # Start 7 actions before the hypothetical M00 report. The J state scans
    # three zeros, then a one. Cell 4 is one, cell 5 zero, then ones from cell 6 through n+2.
    checked=0
    for n in list(range(8,520,2))+[1024,65536]:
        z=run(9,{3,4,*range(6,n+3)},7+35+n+2)
        for j,(s,m,offset) in enumerate(zip(z,markers,shift)):
            t=7-offset
            assert s[t:t+len(m)]==m
            begin=7+35
            stop=s.index("0",begin)
            assert stop-begin+(j<3)==n
        checked+=1
    print("Recovered",checked,"synthetic payloads on all five lines.")

    # An independent check of the finite witnesses for the sharp bounds.
    z=run(9,{3,4,*range(6,83)},30)
    for j,short in enumerate((7,6,7,2,1)):
        ends=[]
        for offset in range(short):
            word=z[j][7-offset:7-offset+short]
            ends.append(blank[j].index(word))
        assert max(ends)<=426
        print("Short window", j, "length",short,"witness starts",ends)

if __name__=="__main__":
    main()
