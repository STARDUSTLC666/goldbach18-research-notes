"""Finite direct-transition checks. The numeric data encode the 36
instructions per table published by Miraclemarvel in the following comments.
https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250#discussioncomment-20820738
https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250#discussioncomment-20821331
No conclusion about failure at all future times is drawn from a timeout.
"""
from math import isqrt
from itertools import product
from pathlib import Path
import sys

here=Path(__file__).resolve().parent
older=here/'R64'/'R63'/'R62'
sys.path.insert(0,str(older if older.exists() else here.parent/'r62'))
from Audit62 import action

tables = {
    (20820738, 1): [65, 7, 22, 12, 0, 16, 8, 20, 7, 36, 49, 25, 30, 26, 3, 26, 60, 40, 63, 44, 60, 48, 63, 46, 71, 56, 60, 56, 58, 62, 1, 22, 69, 66, 51, 24],
    (20821331, 1): [63, 44, 21, 1, 61, 10, 21, 67, 30, 37, 66, 6, 59, 31, 41, 36, 37, 32, 62, 38, 28, 46, 56, 50, 60, 42, 11, 56, 15, 72, 59, 10, 18, 68, 0, 8],
    (20821331, 2): [58, 7, 69, 12, 0, 16, 4, 20, 4, 36, 22, 25, 30, 26, 3, 26, 63, 40, 4, 44, 63, 48, 60, 52, 63, 56, 63, 36, 58, 62, 14, 22, 62, 66, 69, 65],
}

def extract(id,n):
 return {(chr(65+i//2),i%2):action(a) for i,a in enumerate(tables[id,n])}

if not __debug__:
 raise RuntimeError("Use Python with assertions enabled")

def prime(k):return k>=2 and all(k%j for j in range(2,isqrt(k)+1))
def block(n):return (1<<n)-1
def code(p,q):return o,0,block(p+1) | (block(q+1)<<(p+2))
def read(x,goal):
 s,l,r=x
 for n in range(1,20001):
  w,d,s=A[s,r&1]
  if w=='-':break
  if d=='R':l,r=2*l+int(w),r//2
  else:l,r=l//2,4*(r//2)+2*int(w)+l%2
  if (s,l,r)==goal:return n
 raise ValueError(goal,x)
for name,A,start,o in [('LiftEight',extract(20820738,1),'D','A'),('Split18',extract(20821331,1),'A','O'),('Fast18',extract(20821331,2),'D','A')]:
 def W(p):return p in (2,3)or p%6 in (1,5)
 def join(p,q):return (p in (2,3,5)if name=='Split18' else p in (2,3)or p%6==5) and W(q)
 boot=read((start,0,0),code(2,2))
 print(name,'boot',boot,flush=True)
 assert boot=={'LiftEight':37,'Split18':38,'Fast18':17}[name]
 if name=='LiftEight':
  assert read(code(2,6),code(1,7))==32
  print('C(2,6)',read(code(2,6),code(1,7)));continue
 passed=0;missed=[];steps={}
 for p,q in product(range(2,65),repeat=2):
  D=join(p,q)
  steps[p,q]=read(code(p,q),code(p+q,2)if D else code(p-1,q+1))
  if D and not(prime(p)and prime(q)):
   missed.append((p,q));continue
  if not D and prime(p)and prime(q):
   assert any(join(i,p+q-i)for i in range(2,p))
   read(code(p,q),code(p+q,2))
  passed+=1
 assert passed==(3957 if name=='Split18' else 3903)
 print(name,'hits',passed,'direct bad mergers',len(missed),missed[:14],flush=True)
 if name=='Split18':
  assert steps[2,8]==42 and steps[25,3]==160
  print('Examples',steps[2,8],steps[25,3])
  p=q=2;n=boot
  for j in range(400):
   if join(p,q) and not (prime(p) and prime(q)):
    assert (j,p,q,n)==(164,5,25,13648)
    print('first bad merger',j,p,q,n,n+steps[p,q]);break
   u,v=(p+q,2)if join(p,q)else(p-1,q+1); n+=read(code(p,q),code(u,v));p,q=u,v
   assert max(p,q)<=64
  assert read((start,0,0),code(5,25))==13648 and read((start,0,0),code(30,2))==13854
