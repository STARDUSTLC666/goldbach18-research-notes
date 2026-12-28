"""Finite independent checks in absolute coordinates, using Python 3.10+."""
from itertools import product
from math import isqrt
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent/'src'
UP1 = '1LJ1LA_0RL0LB_1RE0LC_---0LL_1RE1RD_1RL0LF_1RG0RH_1RI1RH_0LA0LK_---1RC_1LF1LK_0RG1LB'
UP2 = UP1.replace('1RE1RD','0LJ1RD')
BUILT = '1LJ1LA_0RL0LB_1LE1RM_---0LC_0LB0LE_1RL0LF_1RG0RH_1RI1RH_0LA0LK_---1RC_1LF1LK_0RG1LB_---0RD'
BOOT = '0RN0LC_0RL0LB_1LE1RM_1LJ1LD_0LB0LE_1RL0LF_1RG0RH_1RI1RH_0LD0LK_1LN1RC_1LF1LK_0RG1LB_---0RA_1RO0RC_1LP1LQ_1LI1LP_0RN1LQ'
WHEEL = '1LL1LA_1LK1RC_---1RD_0RI1RE_0RI1RF_0RG1RJ_0LH0RH_1LA1RH_1RF0RB_0RI1RN_0RI1LK_0LK0LM_1LB1LM_0RG1RO_0RI1RP_0RG1RQ_0RG1RF'


def literal(name, variant=False):
    """Parse the two completed machines directly from their Lean rows."""
    text = (ROOT/(name+'.lean')).read_text(encoding='utf-8').split('def table ')[1].split('\n\n')[0]
    text = text.replace('if v then 13 else 5','13' if variant else '5')
    rows = []
    action = r'(none|some \((?:true|false),(?:true|false),\d+\))'
    def encode(a):
        if a=='none':
            return '---'
        w,d,t = a[6:-1].split(',')
        return ('1' if w=='true' else '0') + ('R' if d=='true' else 'L') + chr(65+int(t))
    for label,a,b in re.findall(r'  \| (\d+|_) => \('+action+','+action+r'\)',text):
        assert label == ('_' if len(rows)==16 else str(len(rows)))
        rows.append(encode(a)+encode(b))
    assert len(rows)==17
    return '_'.join(rows)


def pair(p,q):
    return set(range(p+1)) | set(range(p+2,p+q+3))


def traj(table, state, initial, budget):
    rows = table.split('_')
    cells, h = set(initial),0
    for i in range(budget+1):
        yield i,state,h,cells
        if i==budget:
            return
        j = 3*int(h in cells)
        w,d,state = rows[ord(state)-65][j:j+3]
        if w=='-':
            return
        (cells.add if w=='1' else cells.discard)(h)
        h += 1 if d=='R' else -1


def check(table, start, tape, budget, state, head, goal):
    for i,s,h,cells in traj(table,start,tape,budget):
        pass
    assert (i,s,h)==(budget,state,head) and {c-h for c in cells}==goal


def factor(n):
    return next((d for d in range(2,isqrt(n)+1) if n%d==0),n)


def audit_cores():
    for name,table in [('Core12 V1',UP1),('Core12 V2',UP2),('Core13',BUILT)]:
        for n in range(2,49):
            outside = {-3,n+1}
            for _,s,h,tape in traj(table,'C',outside|set(range(n)),2000000):
                assert -2<=h<=n
            d = factor(n)
            if d==n:
                expected = set(range(n-1)) if table==BUILT else set(range(-1,n))
                assert (s,h,tape)==('D',n,outside|expected)
            else:
                expected = set(range(-1,n))-{d-2}
                assert (s,h,tape)==('J',d-2,outside|expected)
        print(name,'guarded exits n=2..48')


def units(table,entry,stop):
    assert table.split('_')[ord(stop)-65][:3]=='---'
    for q in range(2,49):
        check(table,entry,pair(1,q),2,stop,2,{-1}|set(range(1,q+2)))


def audit_boot():
    assert literal('Zero68')==BOOT
    units(BOOT,'N','M')
    check(BOOT,'A',set(),12,'N',-4,pair(2,2))
    seen = {}
    for i,s,h,tape in traj(BOOT,'A',set(),90):
        key = s,frozenset(x-h for x in tape)
        if i<59:
            assert key not in seen
            seen[key]=i
        else:
            assert seen[key]==33+(i-33)%26
    for m,q in product(range(15),[2,3,7]):
        p=2*m+4
        period=4*m*m+26*m+26
        for i,s,h,tape in traj(BOOT,'N',pair(p,q),period):
            if 0<i<period:
                assert s!='N'
        assert (i,s,h,tape)==(period,'N',0,pair(p,q))
    for p,q in product([2,3,5,7,11,13],repeat=2):
        for _,s,h,tape in traj(BOOT,'N',pair(p,q),100000):
            if s=='N' and {c-h for c in tape}==pair(p+q,2):
                break
        else:
            raise AssertionError((p,q))
    print('Boot12 units 47, prime pairs 36, minimal periods 45, first repeat 33 and 59')


def passes(n):
    return n in (2,3) or n%6 in (1,5)


def audit_wheel(v):
    table = WHEEL.replace('1RF0RB','1RN0RB') if v else WHEEL
    assert literal('Wheel68',v)==table
    units(table,'I','C')
    check(table,'A',set(),17,'I',-3,pair(2,2))
    for p,q in product(range(2,49),repeat=2):
        both=passes(p) and passes(q)
        if max(p,q)<=24:
            assert both==(factor(p)==p and factor(q)==q)
        target=pair(p+q,2) if both else pair(p-1,q+1)
        time=2*(p+q)+(13 if both else 9 if passes(p) else 7)
        check(table,'I',pair(p,q),time,'I',1,target)
    for n,s,h,cells in traj(table,'I',pair(25,2),2000):
        assert s!='I' or {x-h for x in cells}!=pair(24,3)
    assert (n,s,{x-h for x in cells})==(1779,'C',{-1}|set(range(1,30)))
    check(table,'A',set(),1283,'I',27,pair(25,3))
    check(table,'A',set(),1352,'I',28,pair(28,2))
    print('Wheel I0='+('1RN' if v else '1RF'),
          'units 47, updates 2209, original window 529, wrong stop 1779, blank error 1283')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    audit_cores()
    audit_boot()
    for v in [False,True]:
        audit_wheel(v)
