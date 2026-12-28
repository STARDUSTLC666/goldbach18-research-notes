from itertools import count
from math import isqrt,lcm
def parts(k,lo=1):
    for i in range(lo,k+1):
        yield (i,)
        for rest in parts(k-i,i+1):
            yield (i,)+rest
def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def first(k,s):
    step=lcm(*s)
    for q in count(max(4,k+3-sum(s))):
        if prime(q)!=prime(q+step):
            return q+step-1,q
for k in range(1,26):
    print(k, max((first(k,s),s) for s in parts(k)))

