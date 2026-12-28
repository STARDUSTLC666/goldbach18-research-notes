"""Independent absolute-coordinate replay of two sparse 18-state orbits.
Only sample return times are tested here. Lean proves all return times.
"""
BINARY = {
    'A1':'1RB', 'B1':'1RG', 'G0':'1RL', 'G1':'0RH', 'H0':'0LK',
    'K0':'0LG', 'K1':'1LL', 'L0':'0RL', 'L1':'1LM', 'M0':'0LK',
    'M1':'1LK', 'O1':'1RA',
}

WEAVE = {
    'A1':'1RB', 'B0':'0RR', 'B1':'1RG', 'G0':'0LL', 'G1':'0RH',
    'H0':'0LK', 'H1':'1RI', 'I0':'0LJ', 'I1':'1RH', 'J0':'1LP',
    'J1':'1LJ', 'K0':'0RG', 'K1':'1LL', 'L0':'0LB', 'L1':'1LM',
    'M0':'0LL', 'M1':'1LK', 'O1':'1RA', 'P0':'0RO', 'R0':'1RK',
}


def check(table, state, clock, pattern, rounds):
    tape = {0,1,2,4,5,6,7}
    head, s, t = 0, 'O', 0
    seen = set()
    for n in range(rounds+1):
        while t < clock(n):
            key = s + str(int(head in tape))
            w,d,s = table[key]
            seen.add(key)
            (tape.add if w=='1' else tape.discard)(head)
            head += 1 if d=='R' else -1
            t += 1
        expected = {i for i,c in enumerate(pattern(n)) if c=='1'}
        assert s==state and t==clock(n)
        assert {k-head for k in tape} == expected
    assert seen==set(table)
    print(state, 'transitions',len(seen), 'returns',rounds+1, 'last step',t)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    check(BINARY,'G',lambda n:10*2**n+9-n,lambda n:'0'*(n+3)+'10'+'1'*8,15)
    check(WEAVE,'L',lambda n:5*n*n+25*n+71,lambda n:'00'+'10'*(n+2)+'0'+'11001111',200)
