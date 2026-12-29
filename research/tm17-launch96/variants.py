"""Direct finite cross-check of the one-edit search and the launch formulas."""
from pathlib import Path
from itertools import product

s=Path(__file__).with_name('table.txt').read_text().strip()
abc='ABCDEFGHIJKLMNOPQ'
m={a+str(j):r[3*j:3*j+3] for a,r in zip(abc,s.split('_')) for j in [0,1]}
assert len(m)==34
def run(start,limit,marks=()):
    h,w=0,set(marks)
    for i in range(limit+1):
        yield i,start,h,w
        op=m[start+str(int(h in w))]
        if op=='---':break
        val,side,start=op
        (w.add if val=='1' else w.discard)(h)
        h+=1 if side=='R' else -1
def exact(h,w,n):
    p=n-3
    return w=={h-p,*range(h-p+2,h+1),h+2,h+3,h+4}
for d in range(2,102,2):
    t=d*d+13*d+47
    i,state,h,w=next(z for z in run('D',t,[-d]) if z[0]==t)
    assert state=='M' and exact(h,w,d+4)
print('Even distances 2 to 100 verified.')
hits=[]
count=0
for key,old in list(m.items()):
    for v in ['---']+[''.join(a) for a in product('01','LR',abc)]:
        if v==old:continue
        m[key]=v
        for start in abc:
            count+=1
            for i,state,h,w in run(start,68):
                if state=='M' and len(w)==6 and exact(h,w,6):
                    hits.append((i,start,key,v))
        m[key]=old
print(count,'edited starts, plus',len(abc),'unchanged starts')
for start in abc:
    assert not any(state=='M' and exact(h,w,6) for i,state,h,w in run(start,68))
assert sorted(hits)==[(i+32,a,'H0','1LQ')for i,a in enumerate('QOJDP')]+[(68,'Q','H0','1RA')]
for hit in sorted(hits):print(*hit)
m['H0']='1RA'
states={t:(state,tuple(sorted(i-h for i in w)))for t,state,h,w in run('Q',400)}
assert states[188]==('M',(-5,-3,-2,-1,0,2,3,4))
assert states[398]==states[400]
print('Second launch checked at 188, 398 and 400.')
