"""Check Fold and the three-step detour directly from their two-symbol rules."""
from pathlib import Path

root = Path(__file__).resolve().parent
rows = (root / "table.txt").read_text().strip().split("_")
assert len(rows) == 17 and all(len(r) == 6 for r in rows)
fold = {chr(65+i)+str(b): r[3*b:3*b+3] for i,r in enumerate(rows) for b in (0,1)}
assert fold["E0"] == "1LP"
detour = fold | {"E0": "1RP"}


def run(m, state, ones, steps):
    head = 0
    tape = set(ones)
    path = []
    for _ in range(steps):
        key = state + str(int(head in tape))
        path.append(key)
        write, direction, state = m[key]
        (tape.add if write == "1" else tape.discard)(head)
        head += 1 if direction == "R" else -1
    return state, head, tape, " ".join(path)


for label, machine, length, maxsteps in (("Fold17",fold,3,3),("Detour",detour,5,5)):
    print(label)
    seam = set(range(-length,length+1))-{0}
    for port,steps in (("P",maxsteps),("Q",1)):
        state,head,tape,path = run(machine,port,seam,steps)
        assert state == "P" and head == -1
        assert tape == (seam|{0} if port == "P" else seam)
        print(f"  {path} -> {state} at {head}, seam={int(0 in tape)}")
    edge = set(range(1,6))
    state,head,tape,path = run(machine,"P",edge,5)
    assert (state,head,tape) == ("C",3,edge)
    print(f"  {path} -> {state} at {head}, unchanged")
print("Finite examples agree.")
