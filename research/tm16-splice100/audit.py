"""Independent protected-window enumeration for the R100 splice tests.
Left-to-right tape strings, absolute positions, no time cutoff.
"""
from itertools import product
from collections import Counter
labels='ABCDEFGHIJKLMNOPQ'
line=('0RK1RA_0LC1RB_1LF1LG_0RB1LP_0LJ0RP_1RF1LM_0LH0LG_1LI1LH_'
      '0RA0RL_0RJ0RP_0RN0RD_0RF1RL_0RB1LG_1RN1RB_---1RB_1LQ1RP_0LE0LO')
source={s+str(i):w[3*i:3*i+3] for s,w in zip(labels,line.split('_')) for i in range(2)}
symbols=labels.replace('M','')
choices=['---']+[''.join(x) for x in product('01','LR',symbols)]
assert len(choices)==65
cases=[('F','11',1,'11',-1),('B','10',1,'10',-1),
       ('F','010',1,'010',0),('B','000',2,'110',-1)]

def probe(tab,case):
    s,t,h,goal,exitpos=cases[case]
    visited=set()
    while True:
        if (s,h,t)==('G',exitpos,goal):return 'ok',len(visited)
        if h<0 or h>=len(t):return 'escape',len(visited)
        if (s,h,t) in visited:return 'loop',len(visited)
        visited.add((s,h,t))
        k=s+t[h]
        if k not in tab:return k,len(visited)
        if tab[k]=='---':return 'halt',len(visited)
        w,d,s=tab[k]
        t=t[:h]+w+t[h+1:]
        h+=1 if d=='R' else -1

def check(free,tests):
    table={k:v for k,v in source.items() if k[0]!='M' and k not in free}
    assert all('M' not in v for v in table.values())
    out=Counter()
    def visit(i,n):
        if i==len(tests):
            out['pass']+=65**n
            return
        result,_=probe(table,tests[i])
        if result=='ok':visit(i+1,n)
        elif result in ['loop','escape','halt']:out[result]+=65**n
        else:
            assert result in free and result not in table
            for a in choices:
                table[result]=a
                visit(i,n-1)
            del table[result]
    visit(0,len(free))
    assert sum(out.values())==65**len(free) and not out['pass']
    print('free',free,'tests',tests,'total',sum(out.values()),dict(out))

assert [probe(source,i) for i in range(4)]==[('ok',2),('ok',2),('ok',5),('ok',5)]
print('Original 17-state table passes all four tests.')
check(['B0','F1','C0','C1','O1'],[0,1,2,3])
check(['F1','C0','Q1','O1'],[3,2])
check(['B0','F1','C0','C1','O1','Q1'],[0,1,2,3])
for patch in [dict(F1='1LC'),dict(F1='1LC',C0='0RB'),
              dict(C0='1LN',C1='1LF',F1='1LG'),dict(F1='1LO',O0='0RB',O1='1LG')]:
    table={k:v for k,v in source.items() if k[0]!='M'}|patch
    print(patch,[probe(table,i) for i in range(4)])

# Add one readable cell to either side. Keep the chosen extra cells
# unchanged at the end, while allowing arbitrary intermediate changes.
cases=[('F','1110',2,'1110',0),('B','1100',2,'1100',0),
       ('F','10100',2,'10100',1),('B','00000',3,'01100',0)]
print('Extended windows')
assert [probe(source,i) for i in range(4)]==[('ok',2),('ok',2),('ok',5),('ok',5)]
check(['B0','F1','C0','C1','O1','Q1'],[0,1,2,3])
