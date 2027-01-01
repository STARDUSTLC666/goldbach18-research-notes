"""Independent finite check. Coordinates are absolute, starting at the separator."""
import re
from pathlib import Path

here = Path(__file__).resolve().parent

def extract(name, parent=None):
    src = (here/'src'/name).read_text()
    p = {} if parent is None else dict(parent)
    for q, b, act, w, right, z in re.findall(
        r'^  \| (\d+|_),(false|true) => (none|some \((false|true),(false|true),(\d+)\))$',
        src, re.M):
        key = 10 if q == '_' else int(q), int(b == 'true')
        p[key] = None if act == 'none' else (int(w == 'true'), 1 if right=='true' else -1, int(z))
    assert len(p)==22
    return p

def code(p):
    def cell(tr):
        if tr is None:
            return '---'
        w, d, q = tr
        return str(w) + ('R' if d>0 else 'L') + chr(65+q)
    return '_'.join(cell(p[s,0])+cell(p[s,1]) for s in range(11))

def duration(n):
    total = 8
    while n:
        n,b = divmod(n,2)
        k = n+1
        total += (4*k**3+21*k*k+26*k+3)//3+2 if b else k*(2*k+1)*(2*k+5)//3+5
    return total

def frames(n):
    words=[]
    while n:
        n,b = divmod(n,2)
        words.append(str(b)+'1'*n+'0')
    return list(reversed(words))

def decode(bits):
    i=q=0
    while i in bits or i+1 in bits:
        assert all(j in bits for j in range(i+1,i+q+1)) and i+q+1 not in bits
        b = int(i in bits)
        i += q+2
        q = 2*q+b
    return q

def execute(p, length, tail, limit):
    """Stop on an absent rule or exact return to the same configuration two ticks ago."""
    tape=set(range(-length,0)) | {i+1 for i in tail}
    head=state=0
    last=[]
    for t in range(limit+1):
        action=p[state,int(head in tape)]
        if action is None:
            return 'halt',t,state,{i-head for i in tape}
        if len(last)==2:
            q,h,u,v=last.pop(0)
            if q==state and h==head and ((h in tape)==u) and ((last[0][1] in tape)==last[0][2]):
                return 'cycle',t-2,state,{i-head for i in tape}
        w,d,q=action
        last.append((state,head,head in tape,w))
        (tape.add if w else tape.discard)(head)
        state=q
        head+=d
    raise AssertionError((length,limit))

def main():
    binary=extract('HalfBinary.lean')
    power=extract('PowerStep.lean',binary)
    assert (here/'table.txt').read_text().splitlines()==[code(binary),code(power)]
    assert {k for k in binary if binary[k]!=power[k]}=={(2,1),(7,1)}
    count=0
    for length in range(1,97):
        n=length-1
        word=''.join(frames(n))
        for tail in [set(),{0,1,5,9}]:
            typ,t,s,tape=execute(binary,length,tail,duration(n)+2)
            assert (typ,t,s)==('halt',duration(n),2)
            expected={-3} | {i+1 for i,b in enumerate(word) if b=='1'} | {i+1+len(word) for i in tail}
            assert tape==expected
            if not tail:
                assert decode({x-1 for x in tape if x>0})==n
            typ,t,s,tape=execute(power,length,tail,duration(n)+2)
            if length & (length-1):
                assert typ=='cycle' and s==7
            else:
                k=length.bit_length()-1
                assert typ=='halt' and s==2
                assert 21*t+67==4*length**3+49*length**2+182*length+63*k
            count+=2
    print('table comparison and',count,'finite two-way runs OK')
    print('n=13', '|'.join(frames(13)), 'steps',duration(13))
    print('length=64 power steps',(4*64**3+49*64**2+182*64+63*6-67)//21)

if __name__=='__main__':
    main()
