"""Finite smoke tests of Packet15. No simulation is used to prove a theorem."""
from pathlib import Path

data = Path(__file__).with_name("table.txt").read_text().strip().split("_")
assert len(data) == 15 and data[-1].endswith("---")
tab = {(chr(65+i), b): w[3*b:3*b+3] for i, w in enumerate(data) for b in (0,1)}
u,v,w = "001000101","00100011000101","010001101"

def frame(n):
    return ''.join((w if q == 2 else v) + '1'*(n-q-1) + '0' + u + '1'*(q-1) + '0'
                   for q in range(2,n-1))

def check(xs):
    token = ''.join(map(frame,xs)) + w
    tape = bytearray(map(int,token+"0"))
    x,t,s = 0,0,'C'
    def move():
        nonlocal x,t,s
        a,d,s = tab[s,tape[x]]
        tape[x] = int(a)
        x += 1 if d == "R" else -1
        t += 1
        assert 0 <= x < len(tape) and t < 10000000
    def prime(p):
        return all(p % d for d in range(2,p))
    b = 0
    for n in xs:
        b += (n-3)*(n+23)-5
        while x < b: move()
        good = any(prime(q) and prime(n-q) for q in range(2,n-1))
        assert s in ("CD" if good else "E")
        if not good:
            move()
            assert (x,s,tape[x]) == (b+1,"O",1)
            print(xs,"halt",n,t,x)
            return t
    while x < len(token): move()
    old = tape[:]
    assert (s,tape[x]) == ("B",0)
    move()
    move()
    assert (x,s,tape) == (len(token),"B",old)
    print(xs,"cycle",t-2,x)

assert check([4,6,11,8]) == 2196
check([])
check(list(range(4,41,2)))
check([11])
