"""Cross-check the Lean controller, all successful times and growing blocks."""
from pathlib import Path
import re
import ResetD


def parse_lean():
    src = Path(__file__).with_name('src').joinpath('ResetDBase.lean').read_text()
    block = src.split('def table (u : Slots) : Machine 17\n')[1].split('\n\n')[0]
    opt = r'none|u\.2|some \((?:true|false),(?:true|false),\d+\)'
    op = {}
    for i, text in enumerate(block.splitlines()):
        if i == 2:
            assert text.strip() == '| 2 => u.1'
            op['C0'] = op['C1'] = '?'
            continue
        hit = re.fullmatch(rf'  \| (\d+|_) => \(({opt}),({opt})\)', text)
        assert hit and hit[1] == ('_' if i == 16 else str(i))
        for bit, word in enumerate(hit.group(2, 3)):
            key = chr(65+i)+str(bit)
            if word == 'none':
                op[key] = '---'
            elif word == 'u.2':
                op[key] = '?'
            else:
                w, d, s = word[6:-1].split(',')
                op[key] = ('1' if w=='true' else '0')+('R' if d=='true' else 'L')+chr(65+int(s))
    assert len(op) == 34
    assert {k for k, v in op.items() if v=='?'} == {'C0', 'C1', 'Q1'}
    for k, v in op.items():
        row = ResetD.RAW.split('_')[ord(k[0])-65]
        i = int(k[1])*3
        if v != '?':
            assert row[i:i+3] == v
    assert '((some (true,false,1),some (false,true,2)),some (true,true,2))' in src
    assert ResetD.RAW.split('_')[2] == '1LB0RC'
    assert ResetD.RAW.split('_')[16][3:] == '1RC'
    return op


def walk(op, state, cells, steps):
    cells = set(cells)
    h = 0
    for n in range(steps+1):
        slot = state+str(int(h in cells))
        yield n,h,slot,cells
        cmd = op[slot]
        assert cmd != '?', (n, slot)
        if cmd == '---' or n == steps:
            break
        write, direction, state = cmd
        (cells.add if write=='1' else cells.discard)(h)
        h += 1 if direction=='R' else -1


def trial(n):
    total = 0
    for d in range(n-1, 0, -1):
        t = n-d-1
        total += d+3
        for i in range(t):
            b = d-1-i%d
            total += 2*(i+b)+7 if b else 2*(i+d)+9
        if n%d == 0:
            return total+t+4
        total += n+2
    raise ValueError(n)


def dual(op):
    count = 0
    for p in range(2,25):
        for q in range(2,25):
            if not (ResetD.prime(p) and ResetD.prime(q)):
                continue
            start = trial(p)
            end = start+q+1+trial(q)+2*(p+q)+13
            for i,h,k,bits in walk(op,'B',ResetD.pair(p,q),end):
                if i == start:
                    assert (h,k)==(0,'D0')
                if i == end-(2*(p+q)+13):
                    assert (h,k)==(q+1,'D0')
            assert (i,h,k)==(end,q,'B0')
            assert {x-h for x in bits} == ResetD.pair(p+q,2)
            count += 1
    print('Prime pairs with exact trial/merge times',count)


def growth(op,m):
    times = {}
    when = 152
    for i in range(1,m+1):
        times[when] = '111010'*i+'11011'
        times[when+48*i+54] = '111010'*(i+1)+'11'
        when += 96*i+124
    for i,h,k,bits in walk(op,'D',[],when):
        if i == 87:
            assert (h,k)==(5,'B0')
            assert {x-h for x in bits} == ResetD.pair(4,2)
        if i in times:
            assert (h,k)==(0,'D1')
            assert bits == {j for j,c in enumerate(times.pop(i)) if c=='1'}
        if k=='B0':
            assert {x-h for x in bits} != ResetD.pair(3,3)
    assert i==when and not times
    print('Boot after 87 moves, growing blocks verified for',m,'rounds, elapsed',when)


def misses(op):
    for p,q,t in [(3,3,545),(6,4,1579),(3,9,1474)]:
        for i,h,k,bits in walk(op,'B',ResetD.pair(p,q),t+1):
            if k=='B0' and (p,q)!=(3,3):
                for j in (1,2):
                    assert {x-h for x in bits}!=ResetD.pair(p-j,q+j)
        assert (i,k)==(t,'E1')
        print('Halt after',t,'moves from',p,q)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    op = parse_lean()
    print('Fixed instructions agree with Lean. Abort on C0, C1 or Q1.')
    dual(op)
    growth(op,40)
    misses(op)
