"""R44 fixed transitions, three-cell test and unit prefixes in absolute coordinates."""
from collections import Counter
from itertools import combinations, product

rows = ('1RA1RK 0LM0RB 0LP1LC ---0RQ ---0LJ 0RF1LM 0LG1LH 0LH0LI 0RA1RL '
        '1LP1LJ 1RN1RP 0RL1RF 1LG--- 0RN0RB 0RD1RM 0RO1LC 1LE1RQ').split()
roles = 'ABCDEFGHIJKLMNOPQ'
fixed = {s+str(b): x[3*b:3*b+3] for s,x in zip(roles,rows,strict=True)
         for b in (0,1) if x[3*b] != '-'}
assert len(fixed) == 31


def advance(move, head, tape):
    w, d, s = move
    (tape.add if w == '1' else tape.discard)(head)
    return s, head + (1 if d == 'R' else -1)


def test(option):
    tape, head, state = {0,1,2}, 0, 'M'
    memory = set()
    while head in range(3):
        if (state, head, tape) == ('B',2,{0,2}):
            return 'hit'
        key = state, head, frozenset(tape)
        if key in memory:
            return 'repeat'
        memory.add(key)
        cell = state + str(int(head in tape))
        if cell == 'M1' and option == '---':
            return 'halt'
        move = option if cell == 'M1' else fixed[cell]
        state, head = advance(move,head,tape)
    return 'outside'


def meanings():
    distinct = set()
    pairs = list(combinations(roles,2))
    while True:
        n = len(distinct)
        for s,t in pairs:
            for b in '01':
                u,v = fixed.get(s+b),fixed.get(t+b)
                if not u or not v:
                    continue
                if u[:2] != v[:2] or tuple(sorted([u[2],v[2]])) in distinct:
                    distinct.add((s,t))
        if len(distinct) == n:
            break
    assert set(pairs)-distinct == {('D','M'),('E','M')}
    for s in 'DE':
        assert test(fixed[s+'1']) == 'outside'
    print('role inequalities',len(distinct),'from actions + 2 from local test')


def snapshots(option,n):
    tape, head, state = {0,1,*range(3,10)}, 0, 'O'
    seen = []
    for _ in range(n):
        seen.append((state,head,frozenset(tape)))
        cell = state+str(int(head in tape))
        move = option if cell == 'M1' else fixed[cell]
        state, head = advance(move,head,tape)
    return seen


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    meanings()
    options = ['---'] + [''.join(u) for u in product('01','LR',roles)]
    outcomes = {m:test(m) for m in options}
    accepted = [m for m in options if outcomes[m] == 'hit']
    assert accepted == ['1RB','1RN']
    print('three-cell test',len(outcomes),dict(sorted(Counter(outcomes.values()).items())),accepted)
    cycle = snapshots('1RB',4)
    assert cycle[1] == cycle[3] and cycle[1] != cycle[2]
    state,head,tape = snapshots('1RN',908)[907]
    assert state == 'N' and max(tape)<head and fixed['N0']=='0RN'
    print('C(1,6) 1RB repeats t=1,3')
    print('C(1,6) 1RN reaches N at t=907, head',head,'rightmost one',max(tape))

    # A finite check of the sharpness example, separate from the unbounded
    # proofs of all pair and unit cases in Sharp68.lean.
    example = dict(fixed,D0='0LQ',E0='1LE',M1='1RR',R1='0RB')
    def pair(p,q):
        return set(range(p+1)) | set(range(p+2,p+q+3))
    def prime(n):
        return all(n%d for d in range(2,n))
    for p,q in product(range(1,15),range(2,15)):
        tape, head, state = pair(p,q),0,'O'
        expected = pair(p+q,2) if prime(p) and prime(q) else pair(p-1,q+1)
        for n in range(1,100000):
            cell = state+str(int(head in tape))
            state,head = advance(example[cell],head,tape)
            if p == 1 and n == 2:
                assert state == 'R' and head not in tape
                assert {i-head for i in tape} == {-2,-1,*range(1,q+2)}
                break
            if state == 'O' and {i-head for i in tape} == expected:
                assert p >= 2
                break
        else:
            raise AssertionError((p,q))
    print('Sharp68 finite sample: 169 updates, 13 unit stops with extra 1 at -2')
