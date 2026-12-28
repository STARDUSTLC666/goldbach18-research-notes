import DriftCore62
/-! Common input 7,2 and time 17. M0 need never be specified. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
namespace Goldbach18.Drift62
open Cross49 Seed54 Patch60 Masks61 Change62
variable {k p q n : ℕ} {M : Machine k} {A : Machine 18} {e : Fin 18 → Fin k}
  {z : Fin k} {s : Start} {w : Word}

def subtable (s : Start) := fill s (some 45,none,none)

theorem seven (s : Start) : drift (machine (partialWord (subtable s))) 7 2 17=true := by
  cases s <;> decide +kernel

theorem reject {z : Fin 18} (h : w ∈ space (plan s false true)) (a : w 22=45) :
    ¬Valid (machine w) 14 z := by
  have ext : w ∈ space (subtable s) := by
    apply extend h
    · exact .inr (by rw [a])
    · exact .inl rfl
    exact .inl rfl
  exact Drift62.excluded (M:=machine w) (e:=id) (z:=z) (p:=7) (q:=2) (n:=17)
      (A:=machine (partialWord (subtable s))) (covered ext) (seven s)

end Goldbach18.Drift62
#print axioms Goldbach18.Drift62.seven
#print axioms Goldbach18.Drift62.reject
