"""Exhaust the immediate split of the M0 wrapper, without a time cut on the conclusion."""
from pathlib import Path

def load():
    t=Path(__file__).with_name("solo.txt").read_text().strip().split("_")
    return {chr(i+65)+str(j):s[j*3:j*3+3] for i,s in enumerate(t) for j in (0,1)}

def pose(p,q):
    return ("M",p,{0,*range(2,p+1),*range(p+2,p+2+q)})

def walk(t,p,q):
    s,h,w=pose(p,q)
    i=0
    while True:
        j=s+str(int(h in w))
        yield i,j,h,w
        if t[j]=="---":return
        a,d,s=t[j]
        (w.add if a=="1"else w.discard)(h)
        h+=1 if d=="R"else -1
        i+=1

def route(s):
    t=load()
    t.update({'M0':'0R'+s,s+'1':'1RB',s+'0':'---'})
    return t

def witness(s):
    # Also check the original unaltered B1 after the wrap.
    t=route(s)
    assert t['M0']=='0R'+s and t[s+'1']=='1RB' and t[s+'0']=='---'
    assert [(i,k)for i,k,h,w in walk(t,1,11)]==[(0,'M0'),(1,s+'0')]
    cases=[(3,3,5,3),(5,3,7,3)]
    for p,q,a,b in cases:
        seen={}
        for i,j,h,w in walk(t,p,q):
            if (j[0],h,w)==pose(a,b):break
            if t[j]=='---':return p,q,i,'halt at '+j
            key=(j,h,frozenset(w))
            if key in seen:
                return p,q,i,'repeat of time '+str(seen[key])
            seen[key]=i
            if j=='H0' and t[j]=='0LH' and h<min(w,default=h+1):
                return p,q,i,'forever left on H0'
            assert i<1000,'no certificate'
    raise AssertionError('both rows reached')

if __name__=='__main__':
    print('S, p, q, steps before obstruction, obstruction')
    for s in "ABCDEFGHIJKLMNOPQ":
        if s=='M':continue
        print(s,*witness(s),sep=', ')
