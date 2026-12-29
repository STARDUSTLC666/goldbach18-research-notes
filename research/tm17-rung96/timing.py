"""Optional arithmetic replay. Summing the pass times in blocks of
constant quotient avoids stepping through every individual divisor."""
from functools import lru_cache
from math import isqrt

def min_factor(a):
    return next((d for d in range(2, isqrt(a)+1) if a%d==0), a)

def squares(x):
    return x*(x+1)*(2*x+1)//6

@lru_cache(maxsize=None)
def trial(n):
    # d is the prospective divisor, T-d the pass length, m the final divisor.
    T=n-1
    m=n//min_factor(n)
    d=m
    cost=(T-m)*(n+2)+(n-m+3)
    while d<=T:
        quotient=T//d
        last=T//quotient
        count=last-d+1
        a=quotient-1
        # The sweep cost is quadratic on [d,last]. Add d+3 to obtain the pass.
        cost -= (a+1)*(a+2)*(squares(last)-squares(d-1))
        cost += (2*(a+1)*T+2*a-4)*((d+last)*count//2)
        cost += (5*T+2*a+3)*count
        d=last+1
    return cost,m-1

def arithmetic(n):
    """n even, n-3 prime. Return predicted clock and row data."""
    p=n-2
    s,r=trial(p)
    assert r>0 and trial(p-1)[1]==0
    clock=p+1+s+r+4
    p,q=p-1,3
    attempts=[1,0,0]
    rows=[]
    while p>=2:
        s,r=trial(p)
        clock+=2*p+3+s
        if r:
            attempts[0]+=1
            clock+=r+4
            p,q=p-1,q+1
            continue
        t,r=trial(q)
        clock+=q+2+t
        if r:
            attempts[1]+=1
            clock+=r+q+6
            p,q=p-1,q+1
            continue
        attempts[2]+=1
        d=(q-1)//2
        assert q==2*d+1
        clock+=1+(4+4*d*d+20*d+q+3)+q+9
        rows.append((p+q,p,q,clock))
        p,q=p-1,q+3
    assert p==1
    t,r=trial(q+3)
    assert r
    clock+=q+7+t+r+4+q+3+1
    return clock,p+q,attempts,rows

if __name__=='__main__':
    clock,n,attempts,rows=arithmetic(51206)
    print('Arithmetic replay of the large input')
    print('Sum at exhaustion',n,'counts for left failures, right failures and rises',attempts)
    for i in (1,2,3,256,512,768,1022,1023,1024):
        print('Successful row',i,'sum, left, right, next entry tick',rows[i-1])
    print('Predicted J0 tick',clock)
