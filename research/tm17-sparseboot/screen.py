"""Test a 17-state machine against the Cascade17 two-sided certificate.

Use no arguments to regenerate the complete per-slot compatibility lists.
A given table passes exactly when this mask is inductive for its defined
moves. Failing the test says nothing by itself about reachability.
"""
import argparse
import itertools
import math
import re
from collections import deque
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must remain enabled.")

NAMES = 'ABCDEFGHIJKLMNOPQ'
SLOTS = [s+str(b) for s in NAMES for b in range(2)]
MOVES = [str(w)+d+s for s in NAMES for d in 'LR' for w in range(2)]
BASE = ('0RK0RA_0RB1LM_1LJ0LP_0RE1RQ_0RE0LC_0LM0RF_1LG0LH_1LI1LH_'
        '0RL1RA_0LJ1RI_0RD1RN_1RF1RL_0LG1RB_0RB0RN_1RP1LE_1LO0LB_0RL1RO')
WEST = [(0,1),(1,2),(1,3),(1,3)]
EAST = [(0,1),(2,3),(2,7),(4,5),(6,4),(4,5),(6,6),(8,5),(8,5)]


def parse(label):
    rows = label.split('_')
    if len(rows)!=17 or any(len(row)!=6 for row in rows):
        raise ValueError('Expected 17 rows of six characters each.')
    moves = [row[j:j+3] for row in rows for j in (0,3)]
    if any(m not in MOVES+['---'] for m in moves):
        raise ValueError('Unknown transition.')
    return dict(zip(SLOTS,moves,strict=True))


def follow(slot, move, left, right):
    """All possible successor triples after removing a bit on one side."""
    if move=='---':
        return
    w,d,s = move
    x = int(w)
    if d=='R':
        for r,c in itertools.product(range(9), range(2)):
            if EAST[r][c]==right:
                yield s+str(c), WEST[left][x], r
    else:
        for l,c in itertools.product(range(4), range(2)):
            if WEST[l][c]==left:
                yield s+str(c), l, EAST[right][x]


def closure():
    """Least forward closed set for these two automata from all 0/1-mark starts."""
    table = parse(BASE)
    todo = deque((s+b,l,r) for s in NAMES for b,l,r in
                 [('0',0,0),('1',0,0),('0',1,0),('0',0,1),('0',0,2)])
    good = set(todo)
    while todo:
        slot,l,r = todo.popleft()
        for y in follow(slot,table[slot],l,r):
            if y not in good:
                good.add(y)
                todo.append(y)
    return good


def check_lean(good):
    source = (Path(__file__).parent/'src'/'SparseCert.lean').read_text()
    bits = re.findall(r'if b then 0x([a-f0-9]+) else 0x([a-f0-9]+)',source)
    decoded = {slot: int(bits[i//2][1-i%2],16) for i,slot in enumerate(SLOTS)}
    assert len(bits)==17
    for slot in SLOTS:
        assert decoded[slot]==sum(1<<(9*l+r) for s,l,r in good if s==slot)
    for name,graph in [('west',WEST),('east',EAST)]:
        code = source.split('def '+name+' ')[1].split('\n\n')[0]
        edges = re.findall(r'if b then (\d) else (\d)',code)
        assert [(int(a),int(b)) for b,a in edges]==graph
    assert {r for s,l,r in good if s in ('B1','D1')}=={0,2}


def compatible(slot,move,good):
    for s,l,r in good:
        if s==slot and any(y not in good for y in follow(s,move,l,r)):
            return False
    return True


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('machine', nargs='?', help='underscore-separated 17-state label')
    args = ap.parse_args()
    good = closure()
    check_lean(good)
    print(f'Forward closure contains {len(good)} of {34*4*9} triples.')
    if args.machine:
        table = parse(args.machine)
        outside = [k+'='+m for k,m in table.items() if not compatible(k,m,good)]
        if outside:
            print('Inconclusive. Moves outside this certificate:', *outside)
        else:
            print('Fits. No start with at most one mark reaches a standard pair.')
        return
    rows = {}
    for slot in SLOTS:
        rows[slot] = [m for m in MOVES if compatible(slot,m,good)]
        assert parse(BASE)[slot] in rows[slot] and compatible(slot,'---',good)
        print(slot,len(rows[slot]),*rows[slot])
    print('Counts above omit the always compatible halt.')
    for name,slots in [('All',SLOTS),
                       ('Controller',[s for s in SLOTS if s[0] in 'CDEJOPQ']),
                       ('Eight slots','C0 C1 E1 O0 O1 P0 P1 Q1'.split())]:
        counts = [len(rows[s]) for s in slots]
        print(name, 'defined only', math.prod(counts),
              'including partial tables', math.prod(m+1 for m in counts))


if __name__=='__main__':
    main()
