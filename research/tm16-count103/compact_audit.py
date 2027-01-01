"""Check both compressed and short inputs by running the individual tape actions."""
from audit import simulate, ordered
def certified_gap(n):
    bound=8*n**4+36*n**3+54*n*n+51*n+11
    def cube(m):
        return 4*m**3+24*m*m+50*m+54
    lo=0
    hi=(n+1)**2
    while lo+1<hi:
        mid=(lo+hi)//2
        if cube(mid)>3*bound:
            hi=mid
        else:
            lo=mid
    assert cube(lo)<=3*bound<cube(hi)
    d,r=divmod(cube(hi),3)
    assert not r and bound<d<=2*bound
    c=2*(hi+1)
    assert c**3<=6*bound
    return c,d,bound

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Use Python with assertions enabled')
    for n in range(4,10001):
        c,d,b=certified_gap(n)
        if n>16:
            continue
        t,r=simulate(n,[c])
        t4,a=simulate(n,[4])
        t6,z=simulate(n,[6])
        assert r==a==z==ordered(n)
        assert t6-t4==50*len(r)
        assert t//d==len(r) and t<=b*(1+2*(n-3))
        print(f'n={n} c={c} D={d} T={t} R={len(r)} T4={t4} T6={t6}')
    print('39 literal tape runs and 9997 arithmetic checks passed')
