import CountClock
import Mathlib.Tactic.Ring
/-! Exact cost of an even composite gap. Until the divisor n/2 is met
there are no wrapped residue updates. This gives a cubic polynomial. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace TM17.Three.Count
open Split (sweepCost passCost trialCost mark testTime)
variable {n e t : ℕ}

theorem straight (h : t≤e) : sweepCost e t=t*(2*e+7) := by
  induction t with
  | zero => simp [sweepCost]
  | succ t ih =>
    have eq : t%(e+1)=t := Nat.mod_eq_of_lt (by omega)
    rw [sweepCost,eq,ite_eq_right (by omega),ih (by omega),Nat.succ_mul t (2*e+7)]
    omega

def poly (m t : ℕ) :=
  4*m^3 + 12*m^2*t + 24*m^2 + 6*m*t^2 + 42*m*t + 41*m + 6*t^2 + 27*t + 24

theorem trialExact (m t : ℕ) : 3*trialCost (t+2*m) t=poly m t := by
  induction m generalizing t with
  | zero =>
    have h : trialCost t t=passCost t t + (t+4) := by
      cases t with
      | zero => rfl
      | succ t =>
        rw [trialCost,ite_eq_left (Nat.mod_eq_of_lt (by omega : t+1<t+2))]
    rw [Nat.mul_zero,Nat.add_zero,h,passCost,straight le_rfl]
    unfold poly
    ring
  | succ m ih =>
    let u := t+2*m+1
    have h : t<u+1 := by unfold u;omega
    rw [show t+2*(m+1)=u+1 by unfold u;omega,trialCost,
      ite_eq_right (by rw [Nat.mod_eq_of_lt (by omega)];omega),
      passCost,straight (by omega),Nat.mul_add,Nat.mul_add 3 (u+t+5)]
    rw [show u=t+1+2*m by unfold u;omega,ih]
    unfold poly
    ring

theorem evenMark (m : ℕ) : mark (2*(m+1))=m := by
  unfold mark
  rw [(Nat.minFac_eq_two_iff _).mpr ⟨_,rfl⟩]
  omega

def cubic (m : ℕ) := 4*m^3 + 24*m^2 + 50*m + 54

theorem evenExact (m : ℕ) : 3*extra (2*(m+1))=cubic m := by
  have h := trialExact m 0
  rw [Nat.zero_add] at h
  unfold extra restore testTime
  rw [evenMark,show 2*(m+1)-2=2*m by omega,show 2*(m+1)-m=m+2 by omega]
  unfold poly at h
  unfold cubic
  omega

theorem composite (m : ℕ) (large : 1≤m) : ¬Nat.Prime (2*(m+1)) := by
  intro h
  exact (Nat.prime_def_lt'.mp h).2 2 (by omega) (by omega) ⟨_,rfl⟩

end TM17.Three.Count
#print axioms TM17.Three.Count.trialExact
#print axioms TM17.Three.Count.evenExact
