"""Finite, direct simulation independent of the Lean trace certificates."""
from pathlib import Path
rows = Path(__file__).with_name('table.txt').read_text().strip().split('_')
assert len(rows) == 17 and all(len(row) == 6 for row in rows)
table = [[(int(a[0]), 1 if a[1]=='R' else -1, ord(a[2])-65)
          for a in (row[:3], row[3:])] for row in rows]
count = 0

def scan(state, marker, budget):
    global count
    ones = {marker}
    x = 0
    for t in range(budget+1):
        if state == 12 and x in ones and x+1 not in ones:
            a, b = min(ones), max(ones)
            p, q = x-a, b-x-2
            if (p >= 2 and q >= 3 and (p+q)%2 == 0 and
                ones == {a} | set(range(a+2,x+1)) | set(range(x+2,b+1))):
                count += t
                return t,p,q
        if t < budget:
            bit,d,state = table[state][x in ones]
            (ones.add if bit else ones.discard)(x)
            x += d
    count += budget
    return None

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions must be enabled')
    for q in range(17):
        for i in range(-25,26):
            assert scan(q,i,20000 if i < 0 and q in (3,14) else 100) is None
    print('No valid point seen in 867 finite runs at distances 0..25')
    for r,t,pair in ((27,20622,(23,3)),(35,44832,(31,3)),(57,185824,(53,3))):
        for q,a,d in ((14,-r,0),(3,1-r,1)):
            found = scan(q,a,t+d)
            assert found == (t+d,*pair), (r,q,found)
            print(f'start={chr(65+q)} marker={a} steps={found[0]} pair={pair}')
    print('Total steps',count)
