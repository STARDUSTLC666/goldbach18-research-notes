"""Independent bounded check for the time clause of the 17-state task.

This is a finite test of Long17's halt, not a primality theorem in Lean.
Each bit of candidates and missing is indexed by the integer itself.
"""
from math import isqrt

def verify(t):
    end = 2*t+4
    # Sieve by array slicing, then convert the odd-prime set to an integer.
    a=bytearray(b'\1')*(end+1)
    a[:2]=b'\0\0'
    for p in range(2,isqrt(end)+1):
        if a[p]:
            a[p*p::p]=b'\0'*((end-p*p)//p+1)
    compressed = bytes(sum(a[j+b] << b for b in range(min(8,end+1-j))) for j in range(0,end+1,8))
    candidates=int.from_bytes(compressed,'little')
    missing=((1<<(end+2))-1)//3 - 5   # even bits 4,...,end
    assert missing.bit_count()==t+1
    for p in range(2,end//2+1):
        if not a[p]:continue
        new=missing & ~(candidates<<p)
        if not new:
            assert missing
            witness=(missing&-missing).bit_length()-1
            assert a[witness-p] and a[p] and witness>=4 and p<=witness//2
            print('halt time',t)
            print('maximum even value',end)
            print('verified evens',t+1)
            print('largest necessary smaller prime',p)
            print('first requiring this value',witness)
            print('example',p,'+',witness-p,'=',witness)
            return
        missing=new
    raise ValueError('uncovered value',(missing&-missing).bit_length()-1)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    verify(18641697)
