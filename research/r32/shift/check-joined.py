"""Examples for the merged E/N table. Use 1RD on the spare initial 1-action."""
states='XBCDAFGHIJKLMNOPQR'
rows=('1LO 1RD','0LM 0RB','--- 1RD','1RO 0RB','1RA 1RK','0RF 1LM',
      '0LG 1LH','0LH 0LI','0RA 1RL','1RD 1RC','1RN 1RD','0RL 1RF',
      '1LG 1RB','0RN 0RB','0LP 0RJ','1LQ 1LP','1LA 0LR','0RO 1LR')
tab={s:row.split() for s,row in zip(states,rows,strict=True)}

def pair(p,q):
    return 'O',set(range(p+q+3))-{p+1}

def output(n):
    return 'C',{-1}|set(range(1,n+1))

def run(start,cap=1_000_000):
    s,a=start
    a=a.copy()
    h=0
    for i in range(cap+1):
        code=tab[s][int(h in a)]
        if s in ('C','O') or code=='---':
            yield i,(s,{j-h for j in a}),code
        if code=='---': return
        if code[0]=='1':
            a.add(h)
        else:
            a.discard(h)
        h+=1 if code[1]=='R' else -1
        s=code[2]
    raise TimeoutError("The finite illustration reached its limit")

def check():
    events=list(run(('X',set())))
    times={i:x for i,x,_ in events}
    assert times[20]==pair(2,2)
    assert times[37]==pair(1,3)
    assert events[-1]==(39,output(4),'---')
    for q in range(2,17):
        assert list(run(pair(1,q)))[-1]==(2,output(q+1),'---')
    count=0
    for p in range(2,14):
        for q in range(2,14):
            target=pair(p-1,q+1)
            for i,x,_ in run(pair(p,q)):
                if x==target:
                    assert i>0
                    count+=1
                    break
            else:
                raise AssertionError((p,q))
    print('Blank milestones 20, 37, 39 and all unit samples passed')
    print('Ordinary shift examples verified:',count)

if __name__=='__main__':
    check()
