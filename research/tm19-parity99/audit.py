"""Finite independent trace checks only. See src/Parity19.lean for the theorem."""
from pathlib import Path
import re

labels = "DABEFGHIJKLMNOPQXYZ"
code = ("0RO1LP_0RK1RA_0LM1RB_0LJ0RP_1RF1LM_0LH0LG_1LI1LH_0RA0RL_"
        "0RJ0RP_0RN0RD_0RF1RL_0RX1LG_1RN1RB_1LP1RB_1LQ1RP_0LE0LM_"
        "1RY1RB_---1RZ_0LM1RY")
table = {(s,b):row[3*b:3*b+3] for s,row in zip(labels,code.split("_"),strict=True)
         for b in range(2)}
src = (Path(__file__).resolve().parent / "src" / "Online19.lean").read_text()
rows = re.findall(r"  \| ([A-Z]), (false|true) => (?:some \((false|true),(false|true),([A-Z])\)|(none))",src)
parsed = {(s,int(b=="true")):("---" if n else str(int(w=="true")) + ("R" if d=="true" else "L") + j)
          for s,b,w,d,j,n in rows}
assert len(rows) == 38 and parsed == table
print(labels,code)
def step(s,x,tape):
    action = table[s,x in tape]
    if action == "---":
        return None
    (tape.add if action[0]=="1" else tape.discard)(x)
    return action[2],x + (1 if action[1]=="R" else -1)

def check():
    tape = set()
    s,x = 'D',0
    reached = []
    for t in range(250001):
        if s=="M" and x not in tape and x+1 not in tape:
            y = x+2
            while y in tape:
                y+=1
            n = y-x-2
            if t < 2286:
                reached.append(n)
                print("boot M00",t,n,sorted(i-y for i in tape if i>y))
            assert n%2==1, (t,n)
        if t == 2286:
            print("boot end",s,x,sorted(i-x for i in tape))
            assert s=="M" and {i-x for i in tape}==set(range(-7,1))|{2,3}
            assert reached == [1,3,5,7,7]
        if t<250000:
            s,x = step(s,x,tape)
    print("250000 blank steps OK")
    for n in range(202):
        for context in (set(),{-5,-1,3+n,4+n,6+n}):
            old = set(range(2,n+2))|context
            tape = old.copy()
            s,x='M',0
            for _ in range(2+n):
                s,x=step(s,x,tape)
            assert tape==old|{1}
            if n%2:
                assert (s,x)==("Z",n+2)
                assert step(s,x,tape)==("M",n+1) and tape==old|{1}
            else:
                assert (s,x)==("Y",n+2) and step(s,x,tape) is None
    print("404 artificial parity tests OK")
if __name__=="__main__":
    check()
