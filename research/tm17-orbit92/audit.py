"""Independent one-cell interpreter for Orbit17. No trial or search shortcuts."""
from pathlib import Path
root=Path(__file__).resolve().parent
def read(name):
    parts=(root/name).read_text().strip().split('_')
    assert len(parts)==17 and all(len(x)==6 for x in parts)
    return [(ord(x[k+2])-65,1 if x[k+1]=='R' else -1,int(x[k])) for x in parts for k in (0,3)]
def flip(s):
    return 3-s if s in (0,3) else s
def prime(n):
    return n>=2 and all(n%d for d in range(2,n))
def seed(p,q):
    return set(range(1,p+2))|set(range(p+3,p+q+4))
def main():
    base=read('table.txt')
    m=read('table0.txt')
    assert all(m[2*flip(i//2)+i%2]==(flip(s),d,w) for i,(s,d,w) in enumerate(base))
    print('State 0 starts on the blank tape. A and D are exchanged in table0.txt.')
    count=0
    tape=bytearray(1024)
    state=0
    head=512
    rows=0
    tests=0
    for pstart in range(3,96,2):
        n=pstart+3
        for p in range(pstart,2,-1):
            q=n-p
            bits=seed(p,q)
            while True:
                if state==15 and tape[head]==0 and tape[head-1]==0:
                    cur={i-head for i,b in enumerate(tape) if b}
                    if cur==bits: break
                assert count<30000000 and 1<head<1022
                state,d,tape[head]=m[state*2+tape[head]]
                head+=d
                count+=1
            if p==pstart:
                begin=count
            tests+=1
            if prime(p):
                rows+=1
                print('row',n,'at',begin,'candidate',p,q,'at',count,'head',head-512,
                      'both prime' if prime(q) else 'right composite')
                assert prime(q)==(n<98)
                break
    assert rows==47 and p==89 and q==9 and prime(79) and prime(19)
    print('Completed rows',rows-1,'candidate entries',tests)
    for p,q in ((98,0),(97,1)):
        bits=seed(p,q)
        while True:
            if state==15 and tape[head]==0 and tape[head-1]==0:
                if {i-head for i,b in enumerate(tape) if b}==bits:break
            assert count<30000000 and 1<head<1022
            state,d,tape[head]=m[state*2+tape[head]]
            head+=d
            count+=1
        print('after failure',p,q,'at',count,'head',head-512)
    while state!=5 or any(tape[head:]):
        assert count<30000000 and 1<head<1022
        state,d,tape[head]=m[state*2+tape[head]]
        head+=d
        count+=1
    print('drift',count,'state F','head',head-512,'last mark',max(i for i,b in enumerate(tape)if b)-512)
    assert m[10]==(5,1,0)
    print('F0 writes zero and moves right in F forever.')
if __name__=='__main__':main()
