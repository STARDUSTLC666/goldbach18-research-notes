"""Independent absolute-coordinate trace of the accepted table, with no macro steps."""
import hashlib
import re
from math import isqrt
from pathlib import Path

home = Path(__file__).resolve().parent
raw = (home/'src/TmGoldbach17BlankSearch.lean').read_bytes()
blob = hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
assert blob == 'b7a5fad5d074f55ffd3ce660bde947035b75b5b6'
s = raw.decode()
target = s.split('theorem Conjectures.Goldbach.TmGoldbach17BlankSearch : (')[1].split(') := by\n  exact ⟨ZeroStart')[0]
old = (home/'src/OfficialGoal.lean').read_text().split('def original : Prop := ')[1].split('theorem checked')[0]
assert target.strip() == old.strip()
body = s.split('def prog : Rules S')[1].split('theorem core')[0]
rules = {}
for state, bit, op in re.findall(r'\| ([A-Q]), (true|false) => (.+)',body):
    key = state, bit=='true'
    assert key not in rules
    if op=='none':
        rules[key] = None
    else:
        w,d,j = re.fullmatch(r'some \((true|false),(true|false),([A-Q])\)',op).groups()
        rules[key] = w=='true', (1 if d=='true' else -1), j
assert len(rules)==34 and [k for k in rules if rules[k] is None]==[('O',False)]
print('Verified source blob and original target.', blob)
print('17 states, 33 moves, missing instruction O0.')

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def trace():
    w=set()
    s,h='C',0
    p,q=6,2
    count=0
    for t in range(16000001):
        if s=='B' and h not in w and len(w)==p+q-2 and w==set(range(h-p+1,h))|set(range(h+1,h+q)):
            count+=1
            if (p,q) in {(6,2),(89,9),(87,11),(83,15),(79,19),(98,2)}:
                print('t',t,'p',p,'q',q,'head',h)
            if count==1:
                assert (t,h)==(177,3)
            if (p,q)==(98,2):
                assert t==15219061
                print('Checked',count,'successive candidates through the entry for 100.')
                return
            if not prime(p):
                p,q=p-1,q+1
            elif not prime(q):
                p,q=p-2,q+2
            else:
                p,q=p+q,2
        v,d,s=rules[s,h in w]
        if v:w.add(h)
        else:w.discard(h)
        h+=d
    raise ValueError((p,q))
trace()
