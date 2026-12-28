"""Use with audit.py and Long17.py in this directory, or in out/."""
from pathlib import Path
import sys
from collections import Counter
if not Path(__file__).with_name('audit.py').exists():
    sys.path.insert(0, str(Path(__file__).with_name('out')))
import audit
from Long17 import TABLE


def support(left, right):
    return {-1-i for i, bit in enumerate(left) if bit=='1'} | {
        i for i, bit in enumerate(right) if bit=='1'}


def check(rows,p,q,k,l,r):
    left = '0'+'1'*q+'0'+'1'*p+'000'+l
    if k == 1:
        tag, time, shift = 'one', 5, 1
        inp = '010'+r
        answer = 4, support('1'+left, '10'+r)
    else:
        trial, mark = audit.trial(k)
        if mark == 0:
            assert p>=2 and q>=1
            tag, time, shift = 'prime', trial+2*k+q+2*p+16, -q-2
            inp = '0'+'1'*k+'00'+r
            answer = 1, support('0'*(p-2)+'11000'+l, '0'+'1'*(q+k+1)+'011'+r)
        else:
            assert p>=1
            tag, time, shift = 'composite', trial+5*(mark-1)+2*(p+q+k)+20, -1
            inp = '0'+'1'*k+'0'+r
            answer = 1, support('0'*(p+q-1)+'11000'+l, '0'+'1'*k+'01'+r)
    tape = support(left,inp)
    state,h = 3,0
    for _ in range(time):
        write,direction,state=rows[state,h in tape]
        (tape.add if write else tape.discard)(h)
        h+=direction
    assert answer == (state,{x-h for x in tape}) and h==shift, (tag,p,q,k,h,state)
    if tag=='one':
        assert rows[state,h in tape] is None
    return tag,time


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    rows=audit.program()
    assert audit.encode(rows)==TABLE
    count=Counter()
    steps=0
    for k in range(1,17):
        lo=0 if k==1 else 2 if audit.prime(k) else 1
        for p in range(lo,8):
            for q in range(int(audit.prime(k)),8):
                for l,r in [('', ''), ('1', '1'), ('01101', '00101'), ('1001', '101')]:
                    tag,t=check(rows,p,q,k,l,r)
                    count[tag]+=1
                    steps+=t
    print('k=1..16, p,q at their exact lower bounds through 7, four exterior pairs')
    print(sorted(count.items()),'moves',steps)
    for p,q,k,t in ((79,17,2,203),(67,29,4,251),(89,11,1,5)):
        tag,moves=check(rows,p,q,k,'','')
        assert moves==t
        print(p,q,k,tag,t)
