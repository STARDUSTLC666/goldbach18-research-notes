"""Read the starting-at-zero Lean table and replay the first four rounds."""
from pathlib import Path
import re
from route import checkpoints
if not __debug__: raise RuntimeError("Enable assertions")

root=Path(__file__).parent
table=(root/'label.txt').read_text().strip()
block=(root/'src/GapJResult.lean').read_text().split('def published : Machine 17\n')[1].split('\n\n')[0]
a={}
for i,row in enumerate(table.split('_')):
    for bit,action in enumerate((row[:3],row[3:])):
        a[i,bit]=None if action=='---' else (int(action[0]),1 if action[1]=='R' else -1,ord(action[2])-65)
def fmt(x):
    if x is None:return 'none'
    w,d,s=x
    return f"some ({str(bool(w)).lower()},{str(d==1).lower()},{s})"
assert len(a)==34
expected='\n'.join(f'  | {i if i<16 else "_"} => ({fmt(a[i,0])},{fmt(a[i,1])})'for i in range(17))
assert block==expected
checks=list(checkpoints())
assert len(checks)==42
print('state 0       ',table)
print('per round     ',sum(item[-2]for item in checks),'steps')
print('right rejects ',[(p,q)for p,q,*_,rule in checks if rule.startswith('rightStep')])
t=0
state=0
head=0
ones=set()
def advance(moves):
    global t,head,state
    for _ in range(moves):
        write,direction,state=a[state,int(head in ones)]
        (ones.add if write else ones.discard)(head)
        head+=direction
        t+=1

def check(p,q,history):
    assert state==1
    target={-p,-p-1,*range(1,q+1)}
    target.update(-p-3-i for i,b in enumerate(history) if b=='1')
    assert {pos-head for pos in ones}==target,(t,p,q,head)
history=''
advance(88)
for n in range(5):
    check(5,2,history)
    assert (t,head,len(ones),min(ones)-head)==(88+193526*n,4+58*n,4+56*n,-6-58*n)
    print('round',n,'time',t,'head',head,'ones',len(ones),'leftmost',min(ones)-head)
    if n==4:break
    for p,q,_,i,j,_,moves,rule in checks:
        check(p,q,history)
        advance(moves)
        if rule.startswith('rightStep'):
            history='1'*(p+1)+'0'+history
        check(i,j,history)
print('all 168 macro steps verified')
