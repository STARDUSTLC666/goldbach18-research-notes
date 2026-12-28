"""Directly test the zero-run, marker-one trial. No upstream files needed."""
def bits(n):return '0'*n
def core(x=0,y=0):
    rules={
    'A'+str(x):'0RA','A'+str(1-x):'0RK',
    'B0':'0RB','B1':'1LE','E0':f'{1-y}LG','E1':'---',
    'F'+str(y):'0RF','F'+str(1-y):'0LM',
    'G0':f'{y}LG','G1':f'{1-x}LH','H1':f'{x}LH','H0':f'{x}LI',
    'I0':'0RL','I1':'1RA','K'+str(y):'1RN','K'+str(1-y):'0RD',
    'L'+str(x):'1RL','L'+str(1-x):'1RF',
    'M0':f'{1-y}LG','M1':'1RB','N'+str(y):'0RN','N'+str(1-y):'0RB',
    'D1':'1RO','O0':'0RX','X0':'1RB'}
    return rules
def compress(left,right,state='B'):
    return int('0'+left,2),int('0'+right[::-1],2),state
def run(m,c,stop,n=100_000):
    l,r,s=c
    for i in range(n):
        t=s+str(r%2)
        if i and stop(l,r,s,t):return i,(l,r,s)
        a=m.get(t,'---')
        if a=='---':return i,(l,r,s)
        w,d,s=a
        if d=='L':l,r=l>>1,((r>>1)<<2)+2*int(w)+(l%2)
        else:l,r=l*2+int(w),r>>1
    raise RuntimeError(c)
def pair(p,q):return compress('101'+bits(p-1),'1'+bits(q+1)+'11')
def right(p,q):return compress('1'+bits(p+1)+'101'+bits(q-1),'11')
def factor(n):return max(d for d in range(1,n) if n%d==0)
def hit(p,q):
    a=factor(p)-1
    return compress('1'+bits(p+1-a),bits(a)+'1'+bits(q+1)+'11','D')
def hit2(p,q):
    a=factor(q)-1
    return compress('1'+bits(p+1)+'1'+bits(q+1-a),bits(a)+'11','D')
def runall():
    n=0
    for x in (0,1):
        for y in (0,1):
            m=core(x,y)
            for p in range(2,30):
                for q in (2,3,9,11,12,17):
                    for tape,goal in [(pair(p,q),hit(p,q)),(right(p,q),hit2(p,q))]:
                        i,out=run(m,tape,lambda l,r,s,t:s=='D',100_000)
                        assert out==goal,(x,y,p,q,tape,i,out,goal)
                        n+=1
                    if factor(p)==1:
                        i,out=run(m,hit(p,q),lambda l,r,s,t:t=='B1')
                        assert i==q+2 and out==right(p,q),(i,out,right(p,q))
                        n+=1
            i,out=run(m,pair(1,3),lambda *_:False)
            assert i==1 and out[2]=='E'
    print('direct trial and right-entry checks',n)
if __name__=='__main__':runall()

