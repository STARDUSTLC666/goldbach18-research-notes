"""Finite checks of the sample column and its shortest unary classifiers."""
from math import isqrt
def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

q=31397
if not __debug__:
    raise RuntimeError("Enable assertions")
assert prime(q)
assert not any(prime(q+j) for j in range(1,54))
print('right prime',q,'composite successors checked',53)
def minimum(row):
    for j in range(1,len(row)+1):
        for i in range(j):
            if all(row[x]==row[i+(x-i)%(j-i)] for x in range(j,len(row))):
                return j,i,j-i
for n,expected in [(53,(17,5,12)),(55,(22,14,8))]:
    row=[]
    for p in range(3,n+1,2):
        moves=[(a,p+q-a) for a in range(2,p+1) if prime(a) and prime(p+q-a)]
        assert moves==([(p,q)] if prime(p) else [])
        row.append(prime(p))
    assert minimum(row)==expected
    for i in range(expected[0]):
        for j in range(i+1,expected[0]):
            assert any(row[i+h]!=row[j+h] for h in range(len(row)-j))
    print('3..',n,'states, first return index, period',minimum(row))
    print(' '.join(f"{2*i+3}:{int(value)}" for i,value in enumerate(row)))
