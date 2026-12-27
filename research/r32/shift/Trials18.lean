import TrialSplit
/-! Concrete instances with all ten control actions free. -/
set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace SesameDown.Window

structure Ten where
  d : Option (Move 18)
  e : Option (Move 18)
  j : Option (Move 18)
  o : Option (Move 18)
  p0 : Option (Move 18)
  p1 : Option (Move 18)
  q0 : Option (Move 18)
  q1 : Option (Move 18)
  r0 : Option (Move 18)
  r1 : Option (Move 18)

namespace Ten
variable (c : Ten)
def table := fixed c.d c.e c.j c.o c.p0 c.p1 c.q0 c.q1 c.r0 c.r1
def core : Penultimate c.table :=
  proofCore c.d c.e c.j c.o c.p0 c.p1 c.q0 c.q1 c.r0 c.r1

def clock (p : ℕ) : ℕ :=
  if p=2 then 3 else if p=3 then 12 else if p=5 then 72 else if p=7 then 206 else 806

theorem clocks {p : ℕ} (h : p ∈ [2,3,5,7,11]) : Trial c.core p (clock p) := by
  simp at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem cost (laws : pairRules c.table 14) {p q t : ℕ} (h : p ∈ [2,3,5,7,11])
    (hq : 2 ≤ q) (ht : 0 < t)
    (path : run c.table (pair 14 p q) t =
      some (if q.Prime then pair 14 (p+q) 2 else pair 14 (p-1) (q+1))) :
    clock p + p + 2*q + (if q.Prime then 7 else 4) ≤ t := by
  have hp : p.Prime := by
    simp at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide
  split_ifs at path ⊢
  · exact trial_merge c.core laws hp hq (c.clocks h) ht path
  exact trial_shift c.core laws hp hq (c.clocks h) ht path

end Ten
end SesameDown.Window
#print axioms SesameDown.Window.Ten.clocks
#print axioms SesameDown.Window.Ten.cost
