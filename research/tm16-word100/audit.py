"""Check finite examples, including both ends of the slot collision."""
from pathlib import Path
import re
base=Path(__file__).resolve().parent.parent/'tm16-local99'
keys='DABEFGHIJKLMNOPQ'
rows=(base/'table0.txt').read_text().strip().split('_')
table={}
for state,row in zip(keys,rows):
    for bit in (0,1):
        w,d,q=row[3*bit:3*bit+3]
        table[state+str(bit)] = int(w), 1 if d=='R' else -1,keys[ord(q)-65]

def run(s,ones,steps):
    ones=set(ones)
    h=0
    out=[]
    for _ in range(steps):
        slot=s+str(int(h in ones))
        out.append(slot)
        w,d,s=table[slot]
        (ones.add if w else ones.discard)(h)
        h+=d
    return out

def stream(slots):
    # The parity set tracks positive P runs. The only other memory
    # is a fixed queue of up to nine state labels.
    history=''
    active=set()
    for i,key in enumerate(slots):
        state=key[0]
        if state=='Q' and 0 in active:
            yield i
        if state=='P':
            active={1-x for x in active}
            if len(history)==9 and history[:3]=='MOP':
                active.add(1)
        else:
            active.clear()
        history=(history+state)[-9:]

def regex(slots):
    letters=''.join(x[0] for x in slots)
    return [m.start()+9+len(m.group(1)) for m in re.finditer('(?=MOP.{6}((?:PP)+)Q)',letters)]

blank=run('D',[],250000)
assert not regex(blank) and not list(stream(blank))
print('No match in the first 250000 blank-run labels.')
for n in range(10,402,2):
    # Successful exit from n-2 and hypothetical empty exit from n.
    old=run('M',list(range(2,n-3))+[n-2,n-1],2*n+20)
    new=run('M',range(2,n),2*n+20)
    u,t=n+6,n+9
    assert not regex(old) and not list(stream(old))
    assert [t]==regex(new)==list(stream(new))
    assert new[t]=='Q1' and old[u]=='Q1'
    assert all(old[u+j]==new[t+j] for j in range(3-n,n-4))
    assert (old[u-(n-2)],new[t-(n-2)])==('J1','P1')
    assert (old[u+n-4],new[t+n-4])==('G0','G1')
    assert (old[u+n-3],new[t+n-3])==('H0','G1')
print('Both exit types and exact collision endpoints checked at even n from 10 to 400.')
