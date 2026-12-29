"""Generate the same numerical witnesses that RungData.lean checks.
No generated theorem is accepted without kernel reduction and replay."""
from math import isqrt, lcm
from pathlib import Path
import sys

# Decimal expansion of trusted, locally computed bit arrays is large.
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)

def prime(a):
    return a >= 2 and all(a%d for d in range(2, isqrt(a)+1))

def winners(n):
    bound = n-2
    while bound >= 2:
        a = next((i for i in range(bound, 1, -1) if prime(i) and prime(n-i)), None)
        if a is None:
            return
        yield a
        bound = a-1
        n += 2

def packed(v,k):
    return sum(a<<(k*i) for i,a in enumerate(v))

def data(lo,hi,blocks):
    if hi==lo+1:
        return str(blocks[lo])
    j=(lo+hi)//2
    return f'(if j<{j} then {data(lo,j,blocks)} else {data(j,hi,blocks)})'

def main():
    n=51206
    v=list(winners(n))
    assert len(v)==1024 and v[-1]==19
    M=lcm(*range(2,233))
    def inv(p):
        return pow(M,-1,p) if p>232 else 0

    factors={}
    for i,p in enumerate(v+[1]):
        row=n+2*i
        high=v[i-1]-1 if i else n-2
        for a in range(p+1,high+1):
            if a%2==0:
                continue
            b=row-a
            factors[a]=next(t for t in range(2,233)
                            if (t<a and not a%t) or (t<b and not b%t))
    blocks=[packed([factors.get(2048*j+2*k+1,0) for k in range(1024)],8) for j in range(26)]
    expected={
        'mult':str(M),
        'block':data(0,len(blocks),blocks),
        'sol':f'({packed([51205]+v,16)} >>> (16*i))%65536',
        'invL':f'({packed([inv(p) for p in v],16)} >>> (16*i))%65536',
        'invR':f'({packed([inv(n+2*i-p) for i,p in enumerate(v)],16)} >>> (16*i))%65536',
    }
    path=Path(__file__).resolve().parent/'src/RungData.lean'
    for line in path.read_text().splitlines():
        if line.startswith('def '):
            name=line.split()[1]
            if name in expected:
                actual=line.split(' := ',1)[1]
                assert actual==expected.pop(name)
    assert not expected
    print('All five witness constants agree with RungData.lean')
    print('Winners',len(v),'first four',v[:4],'last four',v[-4:])
    print('Odd composite witnesses',len(factors))

if __name__=='__main__':
    main()
