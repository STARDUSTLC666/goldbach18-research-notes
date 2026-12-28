import Drift62
/-! Each witness uses ten common actions and one self-loop.
Neither M0 nor R0 is read by the witness for L0. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 12000
namespace Goldbach18.Drift62
open Cross49 Seed54 Patch60 Masks61 Change62
variable {k p q n : ℕ} {M : Machine k} {A : Machine 18} {e : Fin 18 → Fin k}
  {z : Fin k} {s : Start} {w : Word}

def shared : List ℕ := [29,1,3,13,15,17,14,21,23,25]

def core (j : Slot) (a : Digit) : Plan := fun i =>
  if i.val=j.val then some a else if shared.contains i.val then some (digit (template .one) i) else none

def small (j : Slot) (a : Digit) := machine (partialWord (core j a))

theorem l0 : drift (small 22 45) 7 2 17=true := by decide +kernel
theorem l1 : drift (small 22 46) 7 2 17=true := by decide +kernel
theorem m0 : drift (small 24 49) 5 2 13=true := by decide +kernel
theorem m1 : drift (small 24 50) 5 2 13=true := by decide +kernel


theorem eleven (h : Extends (small 22 45) M e) : ¬Valid M (e 14) z :=
  Drift62.excluded (M:=M) (e:=e) (z:=z) (p:=7) (q:=2) (n:=17) (A:=small 22 45) h l0


end Goldbach18.Drift62
#print axioms Goldbach18.Drift62.l0
#print axioms Goldbach18.Drift62.l1
#print axioms Goldbach18.Drift62.m0
#print axioms Goldbach18.Drift62.m1
#print axioms Goldbach18.Drift62.eleven
