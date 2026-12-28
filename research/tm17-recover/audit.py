"""Replay the public table by ordinary transitions in absolute coordinates."""
from pathlib import Path
from route import steps
import re

if not __debug__:
    raise RuntimeError("turn on assertions")
root=Path(__file__).resolve().parent
label=(root/'label.txt').read_text().strip()
src=(root/'src/RecoverCore.lean').read_text()
table=src.split('def table : Machine 17\n')[1].split('\n\n')[0]
action={}
pattern=r'q0|none|some \((?:true|false),(?:true|false),\d+\)'
def encode(word):
    if word in ('none','q0'):
        return None,'---'
    a,b,c=word[6:-1].split(',')
    result=(a=='true',1 if b=='true' else -1,int(c))
    return result,str(int(result[0]))+('R' if result[1]==1 else 'L')+chr(65+result[2])
rows=[]
for i,line in enumerate(table.splitlines()):
    m=re.fullmatch(rf'  \| (\d+|_) => \(({pattern}),({pattern})\)',line)
    assert m and m[1]==(str(i) if i<16 else '_')
    row=''
    for bit,word in enumerate(m.group(2,3)):
        action[i,bit],suffix=encode(word)
        row+=suffix
    rows.append(row)
assert label=='_'.join(rows)
assert {k for k,v in action.items() if v is None}=={(4,1),(16,0)}

def entry(p,u,k):
    return {-p-1,-p,*range(1,u+1),*range(u+2,u+2+k)}

def replay(n,expected):
    ones=entry(n-2,2,0)
    t=head=0
    state=1
    for p,q,u,k,dt,kind in steps(n):
        assert state==1 and {x-head for x in ones}==entry(p,u,k)
        print(n,t,p,q,u,k,kind)
        for _ in range(dt):
            bit=head in ones
            write,d,state=action[state,bit]
            (ones.add if write else ones.discard)(head)
            head+=d
        t+=dt
    assert (state,head in ones,t)==(16,False,expected)
    assert {x-head for x in ones}=={-1,*range(-q-3,-2),*range(-q-p-5,-q-4)}
    print(n,t,'Q0',p,q)
print(label)
print('sum time p q u k action')
replay(98,3404972)
replay(148,12198544)


def boot():
    assert 'def slot : Slot := some (false,true,6)' in (root/'src/RecoverBoot.lean').read_text()
    assert 'def numbered := number machine 10' in (root/'src/RecoverBoot.lean').read_text()
    raw=dict(action)
    raw[16,0]=(False,1,6)
    def swap(i):
        return 10 if i==0 else 0 if i==10 else i
    numbered={}
    def rename(op):
        if op is None:
            return None
        w,d,s=op
        return (w,d,swap(s))
    for (s,b),op in raw.items():
        numbered[swap(s),b]=rename(op)
    def show(op):
        if op is None:return '---'
        w,d,s=op
        return str(int(w))+('R' if d>0 else 'L')+chr(65+s)
    label='_'.join(show(numbered[s,0])+show(numbered[s,1]) for s in range(17))
    print('Boot starting at state zero')
    print(label)
    ones=set()
    state=head=0
    for i in range(1510):
        if i in (607,1129,1509):
            print(i,state,head,sorted(ones))
        if i==607:assert state==1 and {x-head for x in ones}==entry(8,2,0)
        if i==1129:assert state==16 and head not in ones and {x-head for x in ones}=={-1,*range(-6,-2),*range(-15,-7)}
        if i==1509:
            assert state==4 and head in ones and numbered[state,1] is None
            break
        write,d,state=numbered[state,head in ones]
        (ones.add if write else ones.discard)(head)
        head+=d
boot()

