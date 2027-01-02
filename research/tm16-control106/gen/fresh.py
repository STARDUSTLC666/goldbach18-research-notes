from core import *
from collections import defaultdict
def pack(v,w):
 assert all(0<=a<1<<w for a in v)
 return sum(a<<(i*w)for i,a in enumerate(v))
hs=[];ps=[];h=1;p=0;wp=defaultdict(list)
for t,s in enumerate(slots):
 hs.append(h);ps.append(p)
 if p<h:wp[s].append(t)
 p=max(h,p);h+=1 if bulk>>s&1 else -1
pairs=[p for i in range(16)for p in zip(wp[2*i],wp[2*i+1])]
assert len(pairs)==456
rev=[0]*len(slots)
for k,(i,j)in enumerate(pairs):
 rev[i]=rev[j]=k
print('seed pairs',len(pairs),'span',max(hs))
out='''import Schedule106
/-! Fresh visits certified simultaneously for all sixteen forward
masks, and by reflection for all sixteen backward masks. -/
set_option autoImplicit false
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
namespace R106
'''
for name,a,w in [('height',hs,11),('peak',ps,11),('low',[i for i,j in pairs],11),('high',[j for i,j in pairs],11),('rank',rev,9)]:
 out+=f'def {name} (i : ℕ) : ℕ := ({pack(a,w)} >>> ({w}*i))%{1<<w}\n'
out+="""
theorem climb : ∀ i : Fin 1433,
    (height (i.val+1) : ℤ) = height i.val + sign (bit common (edge i.val)) ∧
    height i.val ≤ peak (i.val+1) ∧ peak i.val ≤ peak (i.val+1) := by
  decide +kernel

theorem paired : ∀ j : Fin 456,
    low j.val≤1433 ∧ high j.val≤1433 ∧
    peak (low j.val)<height (low j.val) ∧ peak (high j.val)<height (high j.val) ∧
    state (low j.val)=state (high j.val) ∧
    edge (low j.val)%2=0 ∧ edge (high j.val)%2=1 ∧
    rank (low j.val)=j.val ∧ rank (high j.val)=j.val := by
  decide +kernel
end R106
"""
(dest/'Fresh106.lean').write_bytes(out.encode())
