import ShiftLinks41
/-! An initial tape with just one marked cell at displacement i. -/
set_option autoImplicit false
namespace Goldbach18.Mirror41.Shift
variable {k : ℕ}

def seed (q : Fin k) (i : ℤ) : Config k :=
  (q,fun j => decide (j = i))

theorem seed_left (q : Fin k) : seed q (-1) = Trace.box q [true] false [] := by
  apply Prod.ext
  · rfl
  funext j
  cases j with
  | negSucc j => cases j <;> rfl
  | ofNat j => cases j <;> rfl

theorem seed_right (q : Fin k) : seed q 1 = Trace.box q [] false [true] := by
  apply Prod.ext
  · rfl
  funext j
  cases j with
  | negSucc j => rfl
  | ofNat j => cases j with
    | zero => rfl
    | succ j => cases j <;> rfl

end Goldbach18.Mirror41.Shift
#print axioms Goldbach18.Mirror41.Shift.seed_left
#print axioms Goldbach18.Mirror41.Shift.seed_right
