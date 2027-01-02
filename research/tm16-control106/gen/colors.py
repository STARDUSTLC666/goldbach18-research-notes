from core import *
from collections import deque
g=[[]for _ in range(48)]
for x,y,p,i,j in trip(allmask,ref):
 g[x].append((y,p,i,j))
 g[y].append((x,p,i,j))
parents={0:(None,0),1:(None,0)}
Q=deque([0,1])
s="""import Links106
/-! The two connected components of the read/write graph leave
exactly two independent bit choices for either genuine direction. -/
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 12000
namespace R106
def Normal (u : Log) := Agrees u full right ∨ Agrees u full left
def root (j : ℕ) := if j=1 ∨ j=11 ∨ j=28 ∨ j=30 ∨ j=31 then 1 else 0
def offset (j : ℕ) := if j<16 then false else bit ink (j-16)
def color (a b : Bool) (j : ℕ) := if j=1 ∨ j=11 then b else a
def put (a b : Bool) (j : ℕ) :=
  (if j=12 ∨ j=14 ∨ j=15 then b else a) ^^ bit ink j

private theorem both {u : Log} (h : Normal u) (i n a b : ℕ) (p : Bool)
    (ok : (link full right i n a b p && link full left i n a b p)=true) :
    Eqn u a b p := by
  rw [Bool.and_eq_true] at ok
  exact h.elim (fun g => arc g i n a b p ok.1) (fun g => arc g i n a b p ok.2)

theorem tree {u : Log} (h : Normal u) :
    ∀ j, j<48 → j≠42 → Eqn u j (root j) (offset j) := by
  have a0 : Eqn u 0 0 false := by simp [Eqn]
  have a1 : Eqn u 1 1 false := by simp [Eqn]
"""
while Q:
 x=Q.popleft()
 for y,p,i,j in g[x]:
  if y in parents:continue
  root=parents[x][0] if parents[x][0]!=None else x
  z=parents[x][1]^p
  parents[y]=(root,z)
  assert root==(1 if y in (1,11,28,30,31)else 0) and z==(0 if y<16 else int(tab()[list(tab())[y-16]][0]))
  s+=f'  have a{y} : Eqn u {y} {root} {str(bool(z)).lower()} := append (both h {i} {j-i-1} {y} {x} {str(bool(p)).lower()} (by decide +kernel)) a{x}\n'
  Q.append(y)
assert len(parents)==47
s+='  intro j l ne\n  interval_cases j\n'
for j in range(48):s+='  · contradiction\n' if j==42 else f'  · exact a{j}\n'
s+="""
theorem palette {u : Log} (h : Normal u) (s : ℕ) (l : s<16) :
    u.color s=color (u.color 0) (u.color 1) s := by
  have a := tree h s (by omega) (by omega)
  unfold Eqn offset at a
  rw [ite_eq_left l,Bool.xor_false] at a
  have b : root s=if s=1 ∨ s=11 then 1 else 0 := by
    unfold root;split_ifs <;> omega
  rw [b,value,ite_eq_left l] at a
  unfold color
  split <;> rename_i k
  · rw [ite_eq_left k] at a;exact a
  · rw [ite_eq_right k] at a;exact a

theorem output {u : Log} (h : Normal u) (s : ℕ) (l : s<32) (ne : s≠26) :
    u.put s=put (u.color 0) (u.color 1) s := by
  have a := tree h (16+s) (by omega) (by omega)
  have b : root (16+s)=if s=12 ∨ s=14 ∨ s=15 then 1 else 0 := by
    unfold root;split_ifs <;> omega
  unfold Eqn offset at a
  rw [b,value,ite_eq_right (by omega : ¬16+s<16),ite_eq_right (by omega : ¬16+s<16),
      Nat.add_sub_cancel_left] at a
  unfold put
  split <;> rename_i k
  · rw [ite_eq_left k] at a;exact a
  · rw [ite_eq_right k] at a;exact a
end R106
#print axioms R106.palette
#print axioms R106.output
"""
(dest/'Colors106.lean').write_bytes(s.encode())
