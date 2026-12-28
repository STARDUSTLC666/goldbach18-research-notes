import FactorFast62
import FactorMid62
/-! Conditional R0 restrictions for the two templates with R0 free. -/
set_option autoImplicit false
set_option maxHeartbeats 55000000
set_option maxRecDepth 40000
namespace Goldbach18.Change62
open Cross49 Patch60 Masks61
variable {w : Word} {s : Start} {z : Fin 18}

def allowed (s : Start) (a b r : Digit) : Bool :=
  match s with
  | .one => true
  | .fast => decide ((a=23 → r ∈ fastLPool) ∧ (b=23 → r ∈ fastMPool))
  | .mid => decide ((a=23 → r ∈ midLPool) ∧ (b=23 → r ∈ midMPool))

theorem allow (h : w ∈ space (plan s false true)) (v : Valid (machine w) 14 z) :
    allowed s (w 22) (w 24) (w 34)=true := by
  cases s with
  | one => rfl
  | fast =>
    unfold allowed
    apply decide_eq_true
    rw [←fastLExact,←fastMExact]
    exact ⟨constrain fastLChecked h v,constrain fastMChecked h v⟩
  | mid =>
    unfold allowed
    apply decide_eq_true
    rw [←midLExact,←midMExact]
    exact ⟨constrain midLChecked h v,constrain midMChecked h v⟩

end Goldbach18.Change62
#print axioms Goldbach18.Change62.allow
