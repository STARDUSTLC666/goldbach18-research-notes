"""Integers used in the kernel-checked longest trace. No imported test data."""
def duration(n):
    cost=0
    for d in range(n-1,0,-1):
        t=n-1-d
        e=d-1
        cost+=e+4
        for i in range(t):
            a=i%d
            cost+=2*(i+1+e)+9 if e==a else 2*(i+1+e-a-1)+7
        if n%d==0:return cost+t+4,d-1
        cost+=e+t+4
    raise ValueError(n)
if __name__=='__main__':
    print("""import LongMoves
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000
namespace TM17.Long.Checked
open Split (testTime mark)""")
    for n in range(2,98):
        c,d=duration(n)
        print(f'theorem t{n} : testTime {n} = {c} := by decide +kernel')
        print(f'theorem z{n} : mark {n} = {d} := by decide +kernel')
    print('end TM17.Long.Checked')
    print('#print axioms TM17.Long.Checked.t97')
