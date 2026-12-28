"""Absolute-coordinate checks of Gap17 using its parameterized Lean source."""
from collections import Counter
from math import isqrt
from pathlib import Path
import re



def program():
    src = Path(__file__).with_name("src").joinpath("GapBase.lean").read_text()
    block = src.split("def table : Machine 17\n")[1].split("\n\n")[0]
    rows = {}
    option = r"j0|none|some \((?:true|false),(?:true|false),\d+\)"
    for i, line in enumerate(block.splitlines()):
        match = re.fullmatch(rf"  \| (\d+|_) => \(({option}),({option})\)", line)
        assert match and match[1] == ("_" if i == 16 else str(i))
        for bit, word in enumerate(match.group(2, 3)):
            if word == "j0":
                assert (i, bit) == (9, 0)
                reset = Path(__file__).with_name("src").joinpath("GapReset.lean").read_text()
                assert 'def resetSlot : Slot := some (false,false,14)' in reset
                act = (False,-1,14)
            elif word == "none":
                assert (i, bit) == (4, 1)
                act = None
            else:
                write, right, state = word[6:-1].split(",")
                act = (write == "true", 1 if right == "true" else -1, int(state))
                assert act[2] < 17
            rows[i, bit] = act
    assert len(rows) == 34
    assert [key for key, op in rows.items() if op is None] == [(4, 1)]
    return rows


def encode(rows):
    def show(act):
        if act is None:
            return "---"
        w, d, s = act
        return str(int(w)) + ("R" if d > 0 else "L") + chr(65+s)
    return "_".join(show(rows[s, 0])+show(rows[s, 1]) for s in range(17))


def prime(n):
    return n > 1 and all(n % j for j in range(2, isqrt(n)+1))


def trial(n):
    cost = 0
    for d in range(n-1, 0, -1):
        t = n-d-1
        cost += d+3
        for i in range(t):
            b = d-1-i%d
            cost += 2*(i+b)+7 if b else 2*(i+d)+9
        if n % d == 0:
            assert (d == 1) == prime(n)
            return cost+t+4, d-1
        cost += n+2
    raise ValueError(n)


def ones(n):
    return '1'*n


def zeros(n):
    return '0'*n


def cells(left, right):
    return {-1-i for i,b in enumerate(left) if b=='1'} | {i for i,b in enumerate(right) if b=='1'}


def pair(p,q):
    return cells(zeros(p-1)+'11','0'+ones(q))


def check(rows,p,u,k,l,r):
    q=u+k
    start_left = zeros(p-1)+'11000'+l
    start_right = '0'+ones(u)+'0'+ones(k)+'00'+r
    first = ones(p+1)+'000'+l
    t,a = trial(p)
    expected={}
    slot=-1
    if a:
        kind='left'
        end=t+2*p+a+5
        left=zeros(p-2)+'11000'+l
        right='0'+ones(u+1)+'0'+ones(k)+'00'+r
    else:
        stamp=t+q+4
        expected[stamp]=(1,zeros(q-1)+'110'+first,'00'+r)
        t2,b=trial(q)
        stamp+=t2
        if b:
            kind='right'
            end=stamp+2*q+b+5
            left=zeros(q-2)+'110'+first
            right='010'+r
        else:
            kind='success'
            slot=stamp+3
            expected[slot]=(9,'0'+ones(q+1)+'0'+first,'0'+r)
            end=slot+2*(p+q)+8
            left=zeros(p+q)+'11000'+l
            right='010'+r
    expected[end]=(1,left,right)
    state,h=1,0
    bits=cells(start_left,start_right)
    for i in range(end+1):
        if i in expected:
            s,L,R=expected.pop(i)
            assert (state,h)==(s,len(L)-len(start_left)),(p,u,k,l,r,i,h)
            assert {x-h for x in bits}==cells(L,R),(p,u,k,l,r,i,bits)
        if i==end:
            break
        if i<=slot or slot==-1:
            assert (state==9 and h not in bits)==(i==slot)
        write,d,state=rows[state,h in bits]
        (bits.add if write else bits.discard)(h)
        h+=d
    assert not expected
    return kind,end


def resume(rows,p,q):
    s=p+q
    steps=trial(p)[0]+q+4+trial(q)[0]+3+2*s+8
    z=0
    n=s+1
    while prime(n):
        steps+=trial(n)[0]+2*n+18
        z+=1
        n+=2
    assert z<=2
    if z==2:
        assert prime(s+1) and prime(3) and s+4==s+1+3
    if min(p,q)<=5 and z:
        assert any(prime(i) and prime(s+2-i) for i in range(2,s+1))
    v,a=trial(n)
    steps+=v+2*n+a+5
    bits=pair(p,q)
    state,h=1,0
    for _ in range(steps):
        write,d,state=rows[state,h in bits]
        (bits.add if write else bits.discard)(h)
        h+=d
    assert state==1 and {x-h for x in bits}==pair(s+2*z,2),(p,q,z)
    return z


def drift(rows):
    bits=set()
    state,h=0,0
    for i in range(512):
        if i>=12:
            assert state==14 and h==-2-(i-12)
            assert bits==set(range(h+1,-1))|{0,2}
        write,d,state=rows[state,h in bits]
        (bits.add if write else bits.discard)(h)
        h+=d


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    rows=program()
    print(encode(rows))
    stats=Counter()
    moves=0
    for p in range(2,17):
        for q in range(2,17):
            for u in range(2,q+1):
                for l,r in [('', ''),('1011','11001')]:
                    kind,t=check(rows,p,u,q-u,l,r)
                    stats[kind]+=1
                    moves+=t
    print('p=2..16 q=2..16 all split positions for u>=2 and two exteriors')
    print(sorted(stats.items()),'steps',moves)
    drift(rows)
    print('blank steps 12..511 checked')
    jumps=Counter(resume(rows,p,q) for p in range(2,24) for q in range(2,24) if prime(p) and prime(q))
    print('all prime pairs through 23, distribution of skips',sorted(jumps.items()))
