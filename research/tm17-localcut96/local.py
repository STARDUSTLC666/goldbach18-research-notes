"""Finite consistency checks for individual substitutions in RADIUS2.md."""
from radius2 import manual
from split import load

def step(t,c):
    s,x,w=c
    j=s+str(int(x in w))
    a,d,s=t[j]
    w=(w|{x}) if a=='1' else (w-{x})
    return s,x+(1 if d=='R'else -1),w

def reach(t,c,d,allowed):
    for i in range(5000):
        if c==d:return
        if c[0]=='M':assert c[1] in allowed and c[1] in c[2]
        c=step(t,c)
    raise AssertionError

def sub(s,h,text):
    return (s,h,{j for j,x in enumerate(text)if x=='1'})
def T(e,t):
    return sub('M',e+t+3,'0'+'1'*(t+1)+'0'+'1'*(e+1)+'0')
def C(b,s,t):
    return sub('I',t,'0'+'1'*t+'0'*s+'1'+'0'*b+'10')
def U(a,b,c):
    return sub('M',a+b+c-1,'1'*a+'0'*b+'1'*c+'01')
def run():
    for h,j,v in sorted(manual):
        tab=load()|{h:'---',j:v}
        if j=='G0':
            x=0 if v=='0LN' else 3
            def phase(k):
                return ('M',x,set(range(x-k,x+1))|{5,6,7}|({3}if not x else set()))
            for k in range(30):
                reach(tab,phase(k),phase(k+(2 if not x else 1)),{x})
        elif v=='1RQ':
            for a in range(1,9):
                for b in range(1,9):
                    for c in range(2,12):
                        z=U(a,b,c)
                        end=U(a-1,b+1,c+1)if a>1 else U(b+1,1,c-1)
                        reach(tab,z,end,{z[1]})
        else:
            for a in range(8):
                for b in range(8):
                    reach(tab,T(a,b),C(a,1,b),{a+b+3})
                    for s in range(1,8):
                        z=C(b,s,a)
                        if a>0:end=C(b,s+1,a-1)
                        elif b>0:end=T(b-1,s)
                        else:end=sub('D',s+3,'0'+'1'*(s+2)+'0')
                        reach(tab,z,end,{a+b+s+2})
        print(h,j,v,'OK')
if __name__=='__main__':run()
