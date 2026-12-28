"""Finite checks for the R59 displacement argument and R57 tape."""
from itertools import combinations
from math import lcm,isqrt

def prime(n):
    return n>1 and all(n%d for d in range(2,isqrt(n)+1))

steps=sorted({lcm(*s) for i in range(8) for s in combinations(range(2,8),i)
              if sum(s)<=7})
maximal=[m for m in steps if all(k==m or k%m for k in steps)]
assert maximal==[7,10,12] and lcm(*steps)==420
print('maximal',maximal)
for m in maximal:
    print(m,[(i,j) for i in range(10,26) if prime(i)
                    for j in range(i+m,26,m) if not prime(j)])

rules="""
1RP 1LF 0LA 1RG 0LP 1LC 0LF 0RQ 1LB 0LJ 1LQ 0RO
0RO 0RH 0LK 1RI 0LJ 1RH 1LP 1LJ 1RP 1LL 1RN 1LM
1RN 1LK 0RO 1RN 0RD 1RR 0RO 1LC 1LE 1RQ --- 1RB
""".split()
def cells(p,q,i):
    return set(range(i,i+p+1)) | set(range(i+p+2,i+p+3+q))
def example(q):
    s,x,t,w='O',0,cells(2,q,0),set()
    for time in range(1,500):
        bit,d,s=rules[2*(ord(s)-65)+(x in t)]
        assert s!='-'
        if bit=='1':
            t.add(x)
        else:
            if 4<=x<=q+4 and x in t:
                w.add(x)
            t.discard(x)
        x+=1 if d=='R' else -1
        if s=='O' and t==cells(2+q,2,x):
            print(f'R57 q={q}: merge at {time}, erasures {sorted(w)}')
            return w
    raise RuntimeError('time limit exceeded')
for q in [11,13,23,25,35]:
    assert example(q)=={7,q+3,q+4}
