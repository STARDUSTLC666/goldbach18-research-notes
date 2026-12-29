import OverlapCriterion
import Mathlib.Tactic.Ring
/-!
Closed form for the exhibited return interval. No claim of
minimality of this interval is needed.
-/
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace TM17.Overlap
open Split (mark testTime trialCost passCost sweepCost)
variable {n e t : ℕ}

theorem shortSweep (h : t≤e) : sweepCost e t=t*(2*e+7) := by
  induction t with
  | zero => rw [sweepCost,Nat.zero_mul]
  | succ t ih =>
    rw [sweepCost,Nat.mod_eq_of_lt (show t<e+1 by omega)]
    rw [ite_eq_right (show t≠e by omega),show t+1+(e-t-1)=e by omega,ih (by omega)]
    ring

def polynomial (i t : ℕ) :=
  4*i^3+12*i^2*t+24*i^2+6*i*t^2+42*i*t+41*i+6*t^2+27*t+24

theorem evenTrial (i t : ℕ) : 3*trialCost (2*i+t) t=polynomial i t := by
  induction i generalizing t with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add]
    have h : trialCost t t=passCost t t+(t+4) := by
      cases t with
      | zero => rfl
      | succ t =>
        rw [trialCost,Nat.mod_eq_of_lt (show t+1<t+2 by omega),ite_eq_left rfl]
    rw [h,passCost,shortSweep (by omega),polynomial]
    ring
  | succ i ih =>
    rw [show 2*(i+1)+t=2*i+(t+1)+1 by omega,trialCost]
    rw [Nat.mod_eq_of_lt (show t<2*i+(t+1)+2 by omega),
      ite_eq_right (show t≠2*i+(t+1)+1 by omega),passCost,shortSweep (by omega)]
    rw [Nat.mul_add 3, Nat.mul_add 3 (2*i+(t+1)+t+5),ih]
    unfold polynomial
    ring

theorem cubic (hn : 2≤n) (he : 2∣n) :
    6*period n=n^3+6*n^2+20*n+60 := by
  have m : mark n=n/2-1 := by rw [mark,(Nat.minFac_eq_two_iff n).mpr he]
  obtain ⟨i,rfl⟩ : ∃ i,n=2*i+2 := ⟨n/2-1,by omega⟩
  have formula := evenTrial i 0
  rw [Nat.add_zero,polynomial] at formula
  rw [period,m,show (2*i+2)/2-1=i by omega,testTime,Nat.add_sub_cancel]
  calc
    _ = 6*(2*(2*i+2)+10+i)+2*(3*trialCost (2*i) 0) := by ring
    _ = _ := by rw [formula];ring

theorem cubicCircuit (h : ∃ t, RepeatAt t) :
    ∃ n u d, (Bad n ∨ TwinsOnly n) ∧ 0<d ∧ 6*d=n^3+6*n^2+20*n+60 ∧
      ∀ j, run board (view seed) (u+j*d)=some (view (anchor n [] [])) := by
  obtain ⟨n,u,bad,_,pos,g⟩ := firstCircuit h
  obtain ⟨hn,he,_⟩ := separate.mpr bad
  exact ⟨n,u,_,bad,pos,cubic (by omega) he,g⟩

end TM17.Overlap
#print axioms TM17.Overlap.evenTrial
#print axioms TM17.Overlap.cubic
#print axioms TM17.Overlap.cubicCircuit
