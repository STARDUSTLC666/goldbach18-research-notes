"""Check that the eleven C0 intervals really come from the four listed runs."""
from pathlib import Path
lines=Path(__file__).with_name('probes.txt').read_text().splitlines()
table=lines[0].split('_')
def op(q,b):
 return table[ord(q)-65][3*b:3*b+3]
def pair(p,q):
 return set(range(1-p,0))|set(range(1,q))
def parse(row):
 d,n,*t=map(int,row.split())
 assert t[n]==len(t)-n-1
 return d,set(t[:n]),set(t[n+1:])
probes=[parse(row) for row in lines[1:]]
origins=[[]for _ in probes]
for p,q,x,y,d in [(4,2,3,3,51),(3,3,6,2,145),(5,3,8,2,289),(5,9,3,11,528)]:
 h=0;w=pair(p,q);s='C';t0=None
 for t in range(d+1):
  if s=='C' and h not in w:
   now={r-h for r in w}
   if t0 is not None and (t-t0,previous,now) in probes:
    origins[probes.index((t-t0,previous,now))].append((p,q,t0,t))
   t0,previous=t,now
  if t==d:
   assert s=='C' and {r-h for r in w}==pair(x,y)
   break
  bit,turn,s=op(s,int(h in w))
  (w.add if bit=='1' else w.discard)(h)
  h+=1 if turn=='R' else -1
for i,witnesses in enumerate(origins):
 assert witnesses
 print(i,witnesses)
