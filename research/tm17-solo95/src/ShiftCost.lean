import ShiftSeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! Every odd left test of 2*k+1 costs at least (k+2)^3 ticks.
The first k attempted divisors are all larger than half the argument.
The next pass contributes even when that divisor divides exactly. -/
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
namespace TM17.Shift
open Split (sweepCost passCost trialCost testTime)

theorem sweepFloor (e t : ℕ) : (2*e+7)*t ≤ sweepCost e t := by
  induction t with
  | zero => simp [sweepCost]
  | succ t ih =>
    rw [sweepCost, Nat.mul_succ]
    have := Nat.mod_le t (e+1)
    split <;> omega

theorem trialFloor (e t : ℕ) : (2*e+7)*t + (e+4) + (t+4) ≤ trialCost e t := by
  have h := sweepFloor e t
  cases e <;> rw [trialCost,passCost]
  · omega
  split <;> omega

private theorem rt (i : ℕ) : (i+1)^2-1=i^2+2*i := by
  have h' : (i+1)^2=i^2+2*i+1 := by ring
  omega

theorem middle (t : ℕ) : (2*t+7)*(t+1) + (t+4) + (t+1+4) + 4 ≤ trialCost t (t+1) := by
  have h := sweepFloor t t
  have l : passCost t (t+1) + (t+1+4) ≤ trialCost t (t+1) := by
    cases t <;> rw [trialCost]
    split <;> omega
  rw [passCost,sweepCost,ite_eq_left (Nat.mod_eq_of_lt (Nat.lt_succ_self t))] at l
  rw [Nat.mul_succ]
  omega

theorem earlyFloor (u t k : ℕ) (eq : t+u+1=k) :
    (k+2)^3 ≤ trialCost (t+2*u+1) t + (k+2)*((t+1)^2-1) := by
  induction u generalizing t with
  | zero =>
    rw [trialCost]
    have a : t%(t+2*0+2)≠t+2*0+1 := by rw [Nat.mod_eq_of_lt (by omega)];omega
    rw [ite_eq_right a,passCost]
    have h := middle t
    have l := sweepFloor (t+1) t
    rw [rt]
    subst k
    linarith only [h,l,Nat.zero_le t]
  | succ u ih =>
    have recStep := ih (t+1) (by omega)
    rw [trialCost]
    have a : t%(t+2*(u+1)+2)≠t+2*(u+1)+1 := by rw [Nat.mod_eq_of_lt (by omega)];omega
    rw [ite_eq_right a,passCost,show t+2*(u+1)=t+1+2*u+1 by omega]
    have l := sweepFloor (t+1+2*u+1+1) t
    have m := Nat.mul_le_mul_right t (show 2*(k+2) ≤ 2*(t+1+2*u+1+1)+7 by omega)
    rw [rt] at recStep
    rw [rt]
    linarith only [recStep,l,m,eq,Nat.zero_le u,Nat.zero_le t]

theorem oddTime (k : ℕ) : (k+3)^3 ≤ testTime (2*k+3) := by
  have h := earlyFloor k 0 (k+1) (by omega)
  rw [show (0+1:ℕ)^2-1=0 by decide,Nat.mul_zero,Nat.add_zero,Nat.zero_add] at h
  unfold testTime
  rw [show 2*k+3-2=2*k+1 by omega]
  exact h

end TM17.Shift
#print axioms TM17.Shift.sweepFloor
#print axioms TM17.Shift.oddTime
