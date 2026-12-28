"""Finite cross-check of the six-mark machine on absolute coordinates."""
from pathlib import Path
from route import steps, tops
import re

def program():
    text=Path('src/ShuttleWatch.lean').read_text()
    source=text.split('def table : Machine 17\n')[1].split('\n\n')[0]
    table=[]
    for i,line in enumerate(source.splitlines()):
        assert line.split()[1]==(str(i) if i<16 else '_')
        row=[]
        for w,d,s in re.findall(r'some \((true|false),(true|false),(\d+)\)',line):
            row.append((w=='true',1 if d=='true' else -1,int(s)))
        assert len(row)==2
        table.append(row)
    assert len(table)==17
    code='_'.join(''.join(str(int(w))+('R'if d==1 else 'L')+chr(65+s)for w,d,s in row)for row in table)
    assert code==Path('label.txt').read_text().strip()
    print(code)
    return table

def pair(p,q):
    return {-p-2,-p,0,q+2,q+3,q+4}

def raw(table,n):
    h,s,t=0,1,0
    marks=pair(n-2,2)
    used=set()
    bit=False
    for p,q,k,kind in steps(n):
        assert s==1 and {x-h for x in marks}==pair(p,q)
        if kind=='right':
            print(' right composite',p,q,'starts',t,'returns in',k)
        for _ in range(k):
            b=h in marks
            if s==3 and b:
                assert h-1 in marks or h+1 not in marks
            if s==1 and b:
                assert h-1 not in marks
            if s in (12,14) and b:
                assert h+1 not in marks
                assert not bit
            bit=b and (s in (1,10) or (s==3 and bit))
            used.add(2*s+b)
            w,d,s=table[s][b]
            (marks.add if w else marks.discard)(h)
            h+=d
            t+=1
    if kind=='win':
        assert s==3 and {x-h for x in marks}=={-p-q-4,-q-2,0,1,2}
        print(' row',n,'first observation',t,'yes',p,q)
    else:
        assert s==1 and {x-h for x in marks}==pair(1,n-1)
        print(' row',n,'first observation',t,'no')
    print(' transitions used',len(used))
    b=h in marks
    assert s not in (12,14)
    bit=b and (s in (1,10) or (s==3 and bit))
    w,d,s=table[s][b]
    (marks.add if w else marks.discard)(h)
    h+=d
    t+=1
    assert bit and h in marks and h+1 in marks
    assert s==(14 if kind=='win' else 12)
    print(' row',n,'adjacent and one-bit observation',t,chr(65+s)+'11')

def visits(table,n,k):
    h,s=0,1
    marks=pair(n-2,2)
    seen=[]
    for _ in range(k):
        b=h in marks
        tag=chr(65+s)+str(int(b))
        if tag not in seen:seen.append(tag)
        w,d,s=table[s][b]
        (marks.add if w else marks.discard)(h)
        h+=d
    print(' visits',n,k,' '.join(seen))
    return seen


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    table=program()
    for n in tops:raw(table,n)
    a=visits(table,7,58)
    b=visits(table,8,103)
    c=visits(table,11,378)
    assert a[-1]=='M1' and a[:-1]==b[:len(a)-1]
    assert c==a+b[len(a)-1:] and len(c)==34

