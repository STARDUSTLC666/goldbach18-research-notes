"""Independent sparse-tape audit of the register, both decisions and
the finite rank witnesses. No external packages are required.
"""
from itertools import product

STATES = "ILFMGHXY"
def parse(text):
    ops = {}
    for state, row in zip(STATES, text.split('_')):
        for bit in (0,1):
            action = row[3*bit:3*bit+3]
            if action!='---':
                ops[state,bit] = action
    return ops

register=parse("---1RL_0RL0RF_1LM1RF_0RL0LG_1LH1LG_0LH0LI")
def decision(want):
    tab=dict(register)
    tab['I',0]='0RX'
    tab['X',0]='0RX'
    tab['X',1]='0RY'
    tab['Y',int(want)]=str(int(want))+'LH'
    return tab

def execute(tab,x,h,limit):
    state='I'
    for t in range(limit+1):
        op=tab.get((state,int(h in x)))
        if op is None or t==limit:
            return t,state,h,x,op
        (x.add if op[0]=='1' else x.discard)(h)
        h+=1 if op[1]=='R' else -1
        state=op[2]

def price(d,t,s=0):
    q,r=divmod(t,d)
    return (2*s+2*d+3)*t+(d+1)*q*(d*(q-1)+2*r)+(2*d+4)*q

def trial(d,t):
    q,r=divmod(t,d)
    clock=price(d,t)
    initial=set(range(1-t,d+1))|{d+2}
    end=set(range(q+1,q+d+3))-{q+d-r+1}
    assert execute(register,initial.copy(),0,clock+1)==(clock,'I',-t,end,None)
    # Place a 1 beyond each boundary, with a gap to the right-hand window.
    s=3
    extra={-t-1,s+q+d+3}
    marks=set(range(1-t,1))|set(range(s+1,s+d+1))|{s+d+2}|extra
    final={h+s for h in end}|extra
    k=price(d,t,s)
    assert execute(register,marks,0,k+1)==(k,'I',-t,final,None)
    clock+=t+q+2
    for want in (True,False):
        limit=clock+27
        t0,state,h,y,act=execute(decision(want),initial.copy(),0,limit)
        assert y==end-{q+1}
        if want==((t+1)%d==0):
            assert (t0,state,h,act)==(clock,'Y',q+2,None)
        else:
            assert (t0,state,h,act)==(limit,'H',q+2-27,'0LH')

def prefix():
    x={-1,0,1,2,3,4,6}
    h=0
    state='I'
    obs=[]
    for i in range(12):
        v=int(h in x)
        a=register[state,v]
        obs.append((state,v,a[:2]))
        (x.add if a[0]=='1' else x.discard)(h)
        h+=1 if a[1]=='R' else -1
        state=a[2]
    seen=set()
    for i in (0,1,2,6,7,10):
        assert obs[i][1]==obs[i+1][1]==1
        seen.add((obs[i][2],obs[i+1][2]))
    assert len(seen)==6
    five=parse("---1RL_---0RF_1LM1RF_---0LG_1LM1LG")
    state='I'
    for i,(_,v,a) in enumerate(obs):
        got=five[state,v]
        assert (got[:2]==a)==(i<11)
        state=got[2]
    print("Six distinct two-move signatures on 11:",sorted(seen))
    print("Five-state witness matches exactly 11 initial moves.")

prefix()
for d,t in product(range(1,25),range(40)):
    trial(d,t)
print("960 pairs checked, d=1..24 and t=0..39.")
print("Both senses checked, 27 further steps sampled on each rejecting branch.")
d,t=4,11
print("Example d=4, t=11: six-state time",price(d,t),"decision time",price(d,t)+t+t//d+2)
