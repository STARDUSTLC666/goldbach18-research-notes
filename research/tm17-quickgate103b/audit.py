"""Absolute-coordinate cross-checks for Gate17 and the two prefix witnesses."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import hashlib
import re
import sys

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled")

root = Path(__file__).resolve().parent
def source(module):
    return (root/'src'/(module+'.lean')).read_text()

def encode(w,d,q):
    return str(int(w=='true'))+('R' if d=='true' else 'L')+chr(65+int(q))

def extract(module, size):
    lines = re.findall(r'^  \| (\d+|_),(false|true) => (none|some \((true|false),(true|false),(\d+)\))$',
                       source(module),re.M)
    slots={}
    for q,b,out,w,d,s in lines:
        i = size-1 if q=='_' else int(q)
        slots[i,b=='true']='---' if out=='none' else encode(w,d,s)
    assert len(slots)==2*size
    return [slots[i,False]+slots[i,True] for i in range(size)]

def reference():
    rows=re.findall(r'^  \| (\d+|_) => if b then \((true|false), (true|false), (\d+)\) else \((true|false), (true|false), (\d+)\)$', source('StreamSim'), re.M)
    assert len(rows)==16
    return [encode(*row[4:7])+encode(*row[1:4]) for row in rows]

def moves(table, limit):
    s=h=0
    tape=set()
    log=[]
    for i in range(limit):
        b=int(h in tape)
        cmd=table[s][3*b:3*b+3]
        if cmd=='---':
            break
        w,d,k=cmd
        log.append((b,cmd[:2],s,h,h+1 in tape))
        (tape.add if w=='1' else tape.discard)(h)
        h+=1 if d=='R' else -1
        s=ord(k)-65
    return log

def public(src,name):
    return src.split('theorem '+name+' : ',1)[1].split(')) := by',1)[0].split()
assert public(source('GateCertified'),'QuickStream.Gate17.publicGoal')==public(
    source('TmGoldbach17BlankSearch'),'Conjectures.Goldbach.TmGoldbach17BlankSearch')
print('Statement agrees with the accepted 17-state target.')
q=reference()
g=extract('Gate17',17)
a=extract('Prefix201',16)
b=extract('Live199',16)
for code,table in [('table0',q),('gate',g),('near',a),('branch',b)]:
    assert (root/(code+'.txt')).read_text().strip().split('_')==table
assert q[:15]==g[:15] and q[15]=='0LE0LM' and g[15:]==['0LE0LQ','---1LG']
print('Four raw tables checked against source.')
r=moves(q,160000)
y=moves(g,160000)
assert len(r)==len(y)==160000
for (bit,act,s,h,right),(bb,aa,v,k,rr) in zip(r,y):
    assert (bb,aa,k,rr)==(bit,act,h,right)
    assert v==(16 if s==12 and not right else s)
print('Quick16 and Gate17 agree through 160000 blank moves.')
for table,n,m in [(a,200,200),(b,199,427)]:
    z=moves(table,500)
    assert len(z)==m
    assert next((i for i,j in enumerate(z) if j[:2]!=r[i][:2]),m)==n
    print('prefix',n,'stop',m)
obs=int(re.search(r'def digit .*?\((\d+) >>>',source('Rules201'))[1])
assert obs==sum((4*bit+2*(act[1]=='R')+int(act[0]))<<(3*i) for i,(bit,act,*_) in enumerate(r[:201]))
assert r[200][0]==0
with TemporaryDirectory() as td:
    run([sys.executable,'-B',str(root/'certify.py'),td],check=True,capture_output=True)
    data=(Path(td)/'proof.cert').read_bytes()
    assert hashlib.sha256(data).hexdigest()==(root/'proof.sha256').read_text().split()[0]
    print(len(data.splitlines()),'proof nodes reconstructed and verified against the manifest.')
