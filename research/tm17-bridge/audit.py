"""Independent finite simulations in absolute coordinates."""
from math import isqrt

if not __debug__:
    raise RuntimeError('Assertions must remain enabled.')

seed = '0RK0RA_0RB1LM_1RE---_1RJ1RQ_1LO1LJ_0LM0RF_1LG0LH_1LI1LH_0RL1RA_1LD0RD_0RD1RN_1RF1RL_0LG1RB_0RB0RN_0RB1LP_0LE0LP_0RL1RC'
alt = '0RK0RA_0RB1LM_1RE0RD_1LJ1RQ_1LO1LD_0LM0RF_1LG0LH_1LI1LH_0RL1RA_1LC---_0RD1RN_1RF1RL_0LG1RB_0RB0RN_0RB1LP_0LE0LP_0RL1RC'
odd = '0RK0RA_0RB1LM_1LE1RA_1RC1RQ_0RB1LJ_0LM0RF_1LG0LH_1LI1LH_0RL1RA_0LO1RA_0RD1RN_1RF1RL_0LG1RB_0RB0RN_0LC0LO_1LD---_0RL0RD'

def trace(board, state, cells, limit):
    tape = set(cells)
    table = board.split('_')
    assert len(table)==17 and board.count('---')==1
    head = 0
    for time in range(limit+1):
        yield time,head,state,tape
        bit = int(head in tape)
        move = table[ord(state)-65][3*bit:3*bit+3]
        if move=='---':
            return
        write,side,state = move
        (tape.add if write=='1' else tape.discard)(head)
        head += 1 if side=='R' else -1

def rel(head, cells):
    return {i-head for i in cells}

def pair(p,q):
    return {-p-2,-p,0,q+2,q+3}

def accepted(p,q):
    return {-p-q-4,-q-2,0,1}

def shortened(p,q):
    return {-p-q-2,-q,0,4,5}

for table,start,t,rest in ((seed,'J',41,set()),(alt,'A',52,{-5})):
    for i,h,s,tape in trace(table,start,[],t):
        pass
    assert i==t and s=='B' and rel(h,tape)==pair(2,2)|rest
    print('Boot',start,t,sorted(rel(h,tape)))

a = set()
for i,h,s,tape in trace(odd,'P',[],5104):
    if s=='B' and h in tape:
        assert h+6 not in tape
    if i in (45,55,104):
        print('Boot P',i,s,sorted(rel(h,tape)))
    if i==45:
        assert s=='D' and rel(h,tape)==accepted(3,3)
    if i==55:
        assert s=='B' and rel(h,tape)==shortened(3,3)
    if i>=104 and (i-104)%50==0:
        assert s=='D' and rel(h,tape)=={-7-6*len(a),1,5,6} | {
            v-6*j for v in (-5,-6) for j in range(len(a))}
        assert h==6+6*len(a)
        a.add(i)
assert len(a)==101
print('Verified 100 consecutive drift blocks for P.')

def prime(n):
    return all(n%d for d in range(2,isqrt(n)+1))

primes = [i for i in range(3,26) if prime(i)]
checked = 0
for table in (seed,alt,odd):
    for p in primes:
        for q in primes:
            limit = 500000
            moment = None
            for i,h,s,c in trace(table,'B',pair(p,q),limit):
                if moment is None and s=='D' and rel(h,c)==accepted(p,q):
                    moment = i
                if moment is None:
                    continue
                if i==moment+10:
                    assert s=='B' and rel(h,c)==shortened(p,q)
                if i>moment+10 and s=='D':
                    break
            assert moment is not None and i<limit and i>moment+10
            d = max(d for d in range(1,q) if (p+q)%d==0)
            assert s=='D' and h not in c and 2<=d<q
            assert rel(h,c)=={d-p-q-3,d-1,d+3,d+4}
            checked+=1
print('Prime-pair reset and largest divisor below q verified in',checked,'cases.')
