import ShiftTimer
/-! Lower bounds use one left test in each earlier row, and
all odd left tests in the first failed row. No density assumption. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5200
namespace TM17.Shift

theorem missFloor (u q : ℕ) : (u+3)^3 ≤ missTime (2*u+3) q := by
  have h := oddTime u
  unfold missTime rightTime bothTime leftTime
  split <;> omega

theorem rowFloor (k : ℕ) : (k+5)^3 ≤ rowTime k := by
  unfold rowTime finish
  rw [spent,winner]
  split
  · have h := oddTime (k+2)
    rw [show k+2+3=k+5 by omega] at h
    unfold riseTime bothTime
    omega
  have h := missFloor (k+2) (num k-(2*(k+2)+3))
  rw [show k+2+3=k+5 by omega] at h
  omega

theorem startFloor (k : ℕ) : (k+4)^2*(k+5)^2+1904 ≤ 4*start k := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    rw [start]
    linarith only [ih,rowFloor k]

variable {n k : ℕ}

theorem noHit (fail : ¬Gold n) (u : ℕ) (bound : 2*u+3≤n) :
    ¬ ((2*u+3).Prime ∧ (n-(2*u+3)).Prime) :=
  fun h => fail ⟨2*u+3,n-(2*u+3),by omega,h⟩

theorem spentFloor (fail : ¬Gold n) (u : ℕ) (bound : 2*u+1≤n) :
    (u+2)^2*(u+3)^2 ≤ 4*spent n u + 36 := by
  induction u with
  | zero => simp [spent]
  | succ u ih =>
    rw [spent,ite_eq_right (noHit fail u (by omega))]
    have h := ih (by omega)
    linarith only [h,missFloor u (n-(2*u+3))]

theorem quartic (fail : ¬Gold (num k)) :
    (num k)^4 + 4*(num k)^2 + 14944 ≤ 32*trigger k := by
  have a := startFloor k
  have b := spentFloor fail (k+3) (by unfold num;omega)
  unfold trigger
  unfold num at *
  linarith only [a,b]

end TM17.Shift
#print axioms TM17.Shift.startFloor
#print axioms TM17.Shift.spentFloor
#print axioms TM17.Shift.quartic
