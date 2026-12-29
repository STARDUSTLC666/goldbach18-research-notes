"""Finite absolute-coordinate checks on the R99 shortest two-cell gate."""
from itertools import product
from pathlib import Path
import re

root=Path(__file__).resolve().parent
letters='ZABDEFGHIJKLMNOPQXYW'
bits={'true':'1','false':'0'}
core='DABEFGHIJKLMNOPQ'
base='0RO1LP_0RK1RA_0LM1RB_0LJ0RP_1RF1LM_0LH0LG_1LI1LH_0RA0RL_0RJ0RP_0RN0RD_0RF1RL_0RO1LG_1RN1RB_1LP1RB_1LQ1RP_0LE0LM'
r99={q+str(i):row[i*3:i*3+3] for q,row in zip(core,base.split('_'))for i in [0,1]}
T=r99.copy()
T.update(Q1='0RX',X0='1LB',X1='0RY',Y0='---',Y1='1LX',Z0='1LW',Z1='1RD',W0='1RW',W1='1RZ')
data=(root/'src/Fast20.lean').read_text()
rules={q+bits[b]:bits[a]+('R'if d=='true'else 'L')+s for q,b,a,d,s in re.findall(
    r'^  \| ([A-Z]), (true|false) => some \((true|false),(true|false),([A-Z])\)$',data,re.M)}
assert rules=={k:v for k,v in T.items() if k!='Y0'}
assert '| Y, false => none' in data
dense='_'.join(T[q+'0']+T[q+'1'] for q in letters)
assert dense==(root/'table.txt').read_text().strip()
print('Table:',dense)
def run(m,s,tape,limit):
    h=0
    tape=set(tape)
    for i in range(limit):
        a=m[s+str(int(h in tape))]
        yield i,s,h,tape,a
        if a=='---':return
        w,d,s=a
        (tape.add if w=='1' else tape.discard)(h)
        h+=1 if d=='R' else -1
def shape(h,p,q):
    return set(range(h-p+2,h+1))|set(range(h+2,h+q+1))
for t,s,h,tape,a in run(T,'Z',[],250000):
    assert a!='---'
    if t in (14,125):
        p=(3 if t==14 else 4)
        assert s=='M' and tape==shape(h,p,p)
        print(f'Blank start reaches ({p},{p}) at {t}.')
for n in range(2,151):
    for tail in (False,True):
        for i,s,h,tape,a in run(T,'Q',list(range(-n+2,2))+([2] if tail else []),6):
            if i==5:
                assert s=='M' and h==-1 and tape==set(range(-n+2,3))-{0}
        assert i==(5 if tail else 2)
        if not tail:assert s=='Y' and a=='---'
print('All synthetic tests passed for lengths 2 through 150.')
def forms():
    for a,b,r,s in product('01','01','XZ','BXZ'):
        m=r99.copy()
        m.update(Q1=a+'RX',X1=b+'RY',Y0='---',Y1='1L'+r)
        for k,v in [(r+b,'1L'+s),(s+a,'0LM')]:
            if k in m and m[k]!=v:break
            m[k]=v
        else:yield m
alphabet=core+'XYZ'
options=['---']+[''.join(z) for z in product('01','LR',alphabet)]
cnt=starts=stops=mx=0
assert len(list(forms()))==9
for m in forms():
    unset=[q+c for q in alphabet for c in '01' if q+c not in m]
    for actions in product(options,repeat=len(unset)):
        cnt+=1
        m.update(zip(unset,actions))
        for q in alphabet:
            starts+=1
            for i,s,h,tape,a in run(m,q,[],175):
                if i>=160:assert s!='M'
                if s=='M':assert tape!=shape(h,4,4)
                if a=='---':
                    stops+=1
                    mx=max(mx,i)
                    assert i<=159
assert mx==159
print(f'9 families, {cnt} assignments, {starts} blank starts, {stops} stops by 174, latest {mx}.')
