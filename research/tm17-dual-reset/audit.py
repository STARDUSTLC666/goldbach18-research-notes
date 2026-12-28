"""Absolute-coordinate cross-check of all exact stops and finite prefixes.
The infinite cases are proved in Lean, never inferred from this test.
Adapted from the Dual17 one-row scan audit.
"""
from pathlib import Path
import re
if not __debug__:
    raise RuntimeError("Run with assertions enabled")

spec = "1RK1RA_0LE0RB_1LB0RC_0RO1LP_0LG---_1LM0RF_1LG0LH_1LH1LI_0RA1RL_???1RQ_1RD1RN_1RF0RL_0LG1RB_0RB0RN_0RJ1RM_0LD1LP_???1RC"
def action(a):
    if a[0]=='-':return None
    if a[0]=='?':return 'slot'
    return int(a[0]),1 if a[1]=='R' else -1,ord(a[2])-65

rows=spec.split('_')
table={(s,b):action(r[3*b:3*b+3]) for s,r in enumerate(rows) for b in range(2)}
choices=[None]+[(w,d,s) for w in (0,1) for d in (-1,1) for s in range(17)]
def encode(move,s):
    if move is None:return 'none'
    if move=='slot':return 'o.1' if s==9 else 'o.2'
    w,d,q=move
    return f"some ({str(bool(w)).lower()},{str(d==1).lower()},{q})"
expected='\n'.join(f"  | {s if s<16 else '_'} => ({encode(table[s,0],s)},{encode(table[s,1],s)})" for s in range(17))
assert expected in Path('src/DualBase.lean').read_text()

def run(cells,state,limit):
    tape=set(cells)
    h=0
    for t in range(limit+1):
        yield t,h,state,tape
        move=table[state,h in tape]
        if move is None:return
        w,d,state=move
        (tape.add if w else tape.discard)(h)
        h+=d

def signal(p,q):
    return set(range(-q-3,-2)) | set(range(-p-q-5,-q-4))

def parse():
    content=Path('src/DualTotal.lean').read_text().split('def lookup :',1)[1].split('def clock',1)[0]
    grid=[]
    for line in content.splitlines():
        if (match:=re.fullmatch(r'  \| (\d+) => fun(?: _ => (none|some \d+))?',line)):
            i,entry=match.groups()
            assert int(i)==len(grid)
            grid.append([int(entry[5:]) if entry and entry.startswith('some ') else None]*69)
        elif (match:=re.fullmatch(r'    \| (\d+) => some (\d+)',line)):
            j,t=map(int,match.groups())
            grid[-1][j]=t
        elif line.strip().startswith('|'):
            assert line.strip() in ('| _ => none','| _ => fun _ => none')
    assert len(grid)==69
    return grid

def display(a):
    if a is None:return '---'
    w,d,s=a
    return f"{w}{'R' if d==1 else 'L'}{chr(65+s)}"

# No width cutoff. Run every hole pair separately, including equivalent prefixes.
horizon=20000
total=late=0
predicted=parse()
src=signal(7,5)
target=signal(11,3)
for i,moveJ in enumerate(choices):
    table[9,0]=moveJ
    for j,moveQ in enumerate(choices):
        table[16,0]=moveQ
        deadline=predicted[i][j]
        limit=horizon if deadline is None else deadline
        for t,h,state,tape in run(src,9,limit):
            if state==9 and h not in tape and len(tape)==len(target):
                assert {u-h for u in tape}!=target
        assert t==limit
        stop=table[state,h in tape] is None
        assert stop==(deadline is not None)
        if stop:
            total+=1
            assert h+100 not in tape
            if t>horizon:
                late+=1
                print('late',display(moveJ),display(moveQ),t)
print('by 20000',total-late)
print('all finite times verified',total)
print('remaining prefixes checked',69**2-total)
assert (total,late)==(1675,6)
