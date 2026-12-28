"""Generate the two Lean row traces from descending trial costs."""
from math import isqrt

def prime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))

def path(n):
    u,k=2,0
    while (p:=n-u-k)>=2:
        q=u+k
        yield p,q,u,k
        if not prime(p):
            u+=1
        elif u==1 or not prime(q):
            u,k=1,q+1
        else:
            return
    raise ValueError(n)

def trial(n):
    cost = 0
    for d in range(n-1, 0, -1):
        t = n-d-1
        cost += d+3
        for i in range(t):
            b = d-1-i%d
            cost += 2*(i+b)+7 if b else 2*(i+d)+9
        if n % d == 0:
            return cost+t+4, d-1
        cost += n+2
    raise ValueError(n)
tops=[98,148]
def steps(n):
 for p,q,u,k in path(n):
  t,a=trial(p);s,b=trial(q)
  if a: yield (p,q,u,k,t+2*p+9-a,'left')
  elif u==1: yield (p,q,u,k,t+6+2*p+8,'thin')
  elif b: yield(p,q,u,k,t+q+2+s+q+2-b+2*p+8,'right')
  else: yield(p,q,u,k,t+q+2+s+2,'win')
def emit():
 print('''import RecoverExit
/-! Generated arithmetic certificates. Every exact step count is checked
in the kernel. The initial configuration is a row input, not the blank tape. -/
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5500000
namespace TM17.Recover
open Split (testTime mark)
variable (q0 : Slot) (l r : Bits)
''')
 for i in sorted(set(a for n in tops for p,q,u,k,t,name in steps(n) for a in ([p,q]if name in ['right','win'] else [p]))):
  ti,z=trial(i)
  print(f'private theorem t{i} : testTime {i}={ti} := by decide +kernel')
  if z:print(f'private theorem z{i} : mark {i}={z} := by decide +kernel')
 for n in tops:
  end=0;proof=''
  for i,(p,q,u,k,t,name) in enumerate(steps(n)):
   pre=f'entry {p} {u} {k} l (false::false::r)'
   if name=='left':
    post=f'entry {p-1} {u+1} {k} l (false::false::r)'
    term=f'left q0 (p:={p}) (by decide) (by decide) {u} {k} l (false::false::r)'
    block=f'leftTime\n  rw [t{p},z{p}]'
   elif name=='thin':
    post=f'entry {p-2} 1 {q+1} l (false::false::r)'
    term=f'thin q0 (p:={p}) (k:={k}) (by decide) (by decide) (by decide) l (false::false::r)'
    block=f'thinTime\n  rw [t{p}]'
   elif name=='right':
    post=f'entry {p-2} 1 {q+1} l (false::false::r)'
    term=f'right q0 (p:={p}) (u:={u}) (k:={k}) (by decide) (by decide) (by decide) (by decide) l (false::false::r)'
    block=f'rightTime bothTime\n  rw [show {u}+{k}={q} by rfl,t{p},t{q},z{q}]'
   else:
    post=f'report {p} {q} l r'
    term=f'win q0 (p:={p}) (u:={u}) (k:={k}) (by decide) (by decide) (by decide) l r'
    block=f'bothTime\n  rw [show {u}+{k}={q} by rfl,t{p},t{q}]'
   tactic,rewrites=block.split('\n  ')
   print(f'''private theorem m{n}_{i} :
    Go (table q0) {t} ({pre}) ({post}) := by
  have g := {term}
  unfold {tactic} at g
  {rewrites} at g
  exact g
''')
   end+=t
   if i:
    print(f'''private theorem seg{n}_{i} :
    Go (table q0) {end} (entry {n-2} 2 0 l (false::false::r)) ({post}) :=
  (Go.plus ({proof}) (m{n}_{i} q0 l r)).time (by decide)
''')
    proof=f'seg{n}_{i} q0 l r'
   else:proof=f'm{n}_{i} q0 l r'
  print(f'''theorem row{n} :
    Go (table q0) {end} (entry {n-2} 2 0 l (false::false::r)) ({post}) :=
  {proof}
''')
 print('end TM17.Recover')
 for n in tops:print(f'#print axioms TM17.Recover.row{n}')
if __name__=='__main__':emit()
