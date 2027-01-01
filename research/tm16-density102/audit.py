"""Direct counting on finite windows. No numerical cutoff is used by Lean."""
from collections import defaultdict
from math import isqrt

for c in range(1,7):
    # The ratio φ(m)/m is unchanged if powers of primes are dropped.
    k=2**(2*c)
    numer=denom=1
    for p in range(2,k+1):
        if all(p%j for j in range(2,isqrt(p)+1)):
            numer*=p-1
            denom*=p
    assert c*numer<=denom
print('Square-factorial totient checks for C from 1 through 6')

def sample(x,n,b=0):
    cap=2*(x+n)+4
    prime=bytearray([1])*(cap+1)
    prime[:2]=bytes(2)
    for p in range(2,isqrt(cap)+1):
        if prime[p]:
            prime[p*p::p]=bytes((cap-p*p)//p+1)
    good=lambda q: q<=b or bool(prime[q])
    groups=defaultdict(list)
    ps=[]
    one=four=0
    for k in range(x+n):
        m=2*k+4
        ps.extend(p for p in (m-3,m-2) if prime[p])
        if k<x:continue
        groups[ps[-1]].append(m)
        one+=good(m-ps[-1])
        four+=any(good(m-p) for p in ps[-4:])
    best=sum(max(sum(good(m-v) for m in seq) for v in range(p+1))
             for p,seq in groups.items())
    assert one<=best<=n and one<=four<=n
    print(x,n,b,one,four,best)

print('start index, length, threshold, largest prime, first four, optimized single candidate')
for x,n in [(0,64),(0,512),(0,2048),(4096,512)]:
    for b in (0,5):sample(x,n,b)
