"""Check the statement text and the normalized table independently."""
from hashlib import sha256
from pathlib import Path
import re

def swap(q):
    return 1-q if q<2 else q

def convert(a):
    if a=='---':return a
    return a[:2]+chr(65+swap(ord(a[2])-65))

def packed(a):
    if a=='none':return '---'
    m=re.fullmatch(r'some \((true|false),(true|false),(\d+)\)',a)
    assert m
    return ('1' if m[1]=='true' else '0')+('R' if m[2]=='true' else 'L')+chr(65+int(m[3]))

def main():
    src=Path('src/RelayTarget.lean').read_text()
    public=src.split('def PublicGoal : Prop := by\n  exact ')[1].split('\n\n')[0]
    h=sha256(public.encode()).hexdigest()
    assert h=='6eea5377a118e81dded30433d6b39ddef868ab4be04dddedf59ffa490396d58c'
    theorem=src.split('theorem suppliedTarget : ')[1].split(' := by')[0]
    initial='let initial : Config := (0, fun _ => false)'
    assert public.count(initial)==1
    assert theorem==public.replace(initial,'let initial : Config := (0, stream.2)')
    print('Reference expression SHA256',h)
    print('Single change to initial tape verified')
    old=Path('label.txt').read_text().strip().split('_')
    rows=Path('label0.txt').read_text().strip().split('_')
    lean=Path('src/RelayZero.lean').read_text().split('def machine0 : Machine 17\n')[1]
    table=lean.split('\n\n')[0].splitlines()
    assert len(old)==len(table)==len(rows)==17
    for s,row in enumerate(table):
        assert row.split()[1]==(str(s) if s<16 else '_')
        entries=re.findall(r'some \((?:true|false),(?:true|false),\d+\)|none',row)
        assert len(entries)==2 and ''.join(map(packed,entries))==rows[s]
        a=old[swap(s)]
        assert rows[s]==convert(a[:3])+convert(a[3:])
    print('State permutation verified on all 34 entries')
    print('_'.join(rows))
    assert rows[0][:3]=='0RA'
    print('On blank input the new state 0 moves right indefinitely')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    main()
