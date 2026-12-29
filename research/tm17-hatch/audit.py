"""Independent transition-level checks for Hatch17. Uses no Lean artifacts."""
from pathlib import Path
from functools import lru_cache
from math import isqrt

root = Path(__file__).resolve().parent
rows = (root / 'table.txt').read_text().strip().split('_')
assert len(rows) == 17 and all(len(r) == 6 for r in rows)
delta = {}
for i, row in enumerate(rows):
    for x in (0,1):
        w, d, s = row[3*x:3*x+3]
        if w == '-':
            assert (i, x, d, s) == (9, 0, '-', '-')
        else:
            assert w in '01' and d in 'LR' and 'A' <= s <= 'Q'
            delta[chr(65+i), x] = (int(w), 1 if d == 'R' else -1, s)
assert len(delta) == 33

def advance(t, s, cells, h=0):
    tape = set(cells)
    for _ in range(t):
        w, d, s = delta[s, h in tape]
        if w:
            tape.add(h)
        else:
            tape.discard(h)
        h += d
    return s, tape, h

def stop(t, s, cells):
    a, tape, h = advance(t, s, cells)
    assert a == 'J' and h not in tape and (a, False) not in delta
    return tape, h

def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n)+1))

@lru_cache(None)
def test(n):
    t = 0
    for d in range(n-1, 0, -1):
        e, i = d-1, n-d-1
        t += e+4
        for a in range(i):
            z = a%d
            t += 2*(a+1+e)+9 if z == e else 2*(a+e-z)+7
        if not n%d:
            return t+i+4
        t += e+i+4
    raise AssertionError(n)

def rewind(n):
    return n-next(d for d in range(n-1,0,-1) if not n%d)+3

def toll(j):
    return j+4+test(j)+rewind(j)

def row(n, k=0, tag=0):
    t = 0
    for q in range(2, n-1):
        p = n-q
        t += test(p)-1
        if not prime(p):
            t += rewind(p)
        else:
            t += q+4+test(q)
            if prime(q):
                if not tag:
                    return t, (p,q)
                t += toll(tag)+q+4
            else:
                t += rewind(q)
            t += p+4
        t += p+10+12*(2**k-1)
    return t, None

def packet(k, n, h=0):
    a = h+2*k+4
    cells = set(range(a, a+n-2)) | {a+n}
    return cells, a+n+1

def launch(k, n):
    return 12*2**(k+1)-6*(k+1)-12+3+2*k+n-2+5

def bits(n):
    return {3+2*i for i in range(n.bit_length()) if n & (1 << i)}

assert (toll(4), toll(6)) == (44, 94)
s, cells, h, t = 'D', set(), 0, 0
for n in range(4097):
    u = 12*n-6*n.bit_count()
    s,cells,h = advance(u-t,s,cells,h)
    assert (s,cells,h) == ('D',bits(n),0)
    t = u
print('D blank binary masks 0..4096 checked')
for k in range(13):
    cells,h = stop(24*2**k-4*k-9, 'D', {2*k+4})
    assert h == 2*k+3
print('single trigger delays k=0..12 checked')
print('n, first pair, ordered pairs, t4, t6, t6-t4, v-u')
for n in range(4,29):
    reps = [(n-q,q) for q in range(2,n-1) if prime(n-q) and prime(q)]
    seed = {n-2,n+1,n+2}
    t, pair = row(n)
    if reps:
        assert pair == reps[0]
        p,q = pair
        log = set(range(n+3)) - {p+1}
        assert advance(t+n,'A',seed) == ('D',log,n+3)
    else:
        assert pair is None
        assert stop(t+n,'A',seed) == ({0} | set(range(4,n+3)),1)
    times = []
    for j in (4,6):
        u = row(n, tag=j)[0]+n
        _,h = stop(u,'A',seed | {n+5,n+j+4})
        assert h == 1
        times.append(u)
    assert times[1]-times[0] == 50*len(reps)
    timed = []
    for k in (0,1,3):
        u = launch(k,n)+row(n,k)[0]+(15 if pair else 0)
        cells,h = packet(k,n)
        stop(u,'D',cells | {h+4})
        timed.append(u)
    assert timed[1]-timed[0] == 20+12*(pair[1]-2 if pair else n-3)
    if n in (4,10,11,18,24,28):
        print(n,pair,len(reps),*times,times[1]-times[0],timed[1]-timed[0],sep=', ')
print('all n=4..28 checked for three and five marks and k=0,1,3')
for jobs in ([(0,4),(3,18),(1,9),(0,10)],[(1,12),(0,11),(3,18)]):
    t,h,cells,failed = 0,0,set(),False
    for k,n in jobs:
        new,h = packet(k,n,h)
        cells |= new
        if not failed:
            d,rep = row(n,k)
            t += launch(k,n)+d
            failed = not rep
    if failed:
        stop(t,'D',cells)
    else:
        s,_,x = advance(t,'D',cells)
        assert s == 'D' and x == h
    print('queue checked', jobs, 'time', t, 'halt' if failed else 'counter')
