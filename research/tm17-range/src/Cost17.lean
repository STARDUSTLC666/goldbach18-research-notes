import Range17
/-! Universal cost bounds for the range-limited trial on the same 17 states.
The unwrapped sweep formula and polynomial below extend the even case of
OverlapClock.lean in R85. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace TM17.Next.Range
open Split (mark testTime trialCost passCost sweepCost)
variable {e t n i d : ℕ}

theorem sweepUpper (e t : ℕ) : sweepCost e t ≤ t*(t+2*e+10) := by
  induction t with
  | zero => rw [sweepCost,Nat.zero_mul]
  | succ t ih =>
    have decomp : (t+1)*(t+1+2*e+10)=t*(t+2*e+10)+(2*(t+1+e)+9) := by ring
    rw [sweepCost,decomp]
    split <;> omega

theorem passUpper (e t : ℕ) :
    passCost e t+(e+t+4) ≤ (e+t+2)^2+7*(e+t+2) := by
  have h := sweepUpper e t
  unfold passCost
  nlinarith

theorem trialUpper (e t : ℕ) :
    trialCost e t ≤ (e+1)*((e+t+2)^2+7*(e+t+2)) := by
  induction e generalizing t with
  | zero =>
    rw [trialCost,Nat.zero_add,Nat.one_mul]
    simpa only [Nat.zero_add] using passUpper 0 t
  | succ e ih =>
    have h := passUpper (e+1) t
    have g := ih (t+1)
    rw [show e+(t+1)=e+1+t by omega] at g
    rw [trialCost,Nat.succ_mul]
    split <;> omega

theorem upper (v : Legal n d) : time n d ≤ d*(n^2+7*n) := by
  have hi := v.small
  have hp := v.pos
  have h := trialUpper (d-1) (n-d-1)
  rw [show d-1+1=d by omega,show d-1+(n-d-1)+2=n by omega] at h
  exact h

theorem straight (h : t≤e) : sweepCost e t=t*(2*e+7) := by
  induction t with
  | zero => rw [sweepCost,Nat.zero_mul]
  | succ t ih =>
    rw [sweepCost,Nat.mod_eq_of_lt (show t<e+1 by omega)]
    rw [ite_eq_right (show t≠e by omega),show t+1+(e-t-1)=e by omega,ih (by omega)]
    ring

def poly (i t : ℕ) :=
  4*i^3+12*i^2*t+24*i^2+6*i*t^2+42*i*t+41*i+6*t^2+27*t+24

/-- The prefix down to the midpoint never wraps and never skips a test. -/
theorem firstHalf (h : 2*i+t≤e) : poly i t ≤ 3*trialCost e t := by
  induction i generalizing e t with
  | zero =>
    have u : passCost e t+(t+4)≤trialCost e t := by
      cases e with
      | zero => rw [trialCost]
      | succ e =>
        rw [trialCost]
        split <;> omega
    rw [passCost,straight (by omega)] at u
    unfold poly
    nlinarith
  | succ i ih =>
    obtain ⟨k,rfl⟩ : ∃ k,e=k+1 := ⟨e-1,by omega⟩
    have h' := ih (e:=k) (t:=t+1) (by omega)
    rw [trialCost,Nat.mod_eq_of_lt (show t<k+2 by omega),
      ite_eq_right (show t≠k+1 by omega),passCost,straight (by omega)]
    have id : poly (i+1) t =
        poly i (t+1)+3*(2*i+t+2+4+t*(2*(2*i+t+2)+7)+(2*i+t+1+t+5)) := by
      unfold poly
      ring
    rw [id]
    have m := Nat.mul_le_mul_left t (show 2*(2*i+t+2)+7≤2*(k+1)+7 by omega)
    omega

theorem lower (hn : 2≤n) : n^3 ≤ 6*testTime n := by
  let i := (n-2)/2
  have hi : 2*i+2≤n ∧ n≤2*i+3 := by unfold i;omega
  have h := firstHalf (e:=n-2) (t:=0) (i:=i) (by omega)
  have step : n^3 ≤ (2*i+3)^3 := Nat.pow_le_pow_left hi.2 _
  have p : (2*i+3)^3 ≤ 2*poly i 0 := by
    unfold poly
    nlinarith
  unfold testTime
  omega

theorem growth (hn : 2≤n) :
    time n n.sqrt ≤ n.sqrt*(n^2+7*n) ∧ n^3 ≤ 6*testTime n :=
  ⟨upper (square hn).toLegal,lower hn⟩

theorem asymptotic (hn : 49≤n) : 6*(n.sqrt*(n^2+7*n)+n) < n^3 := by
  have hs : 7 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  have hh : n.sqrt*n.sqrt ≤ n := Nat.le_sqrt.mp le_rfl
  have u : 7*n.sqrt ≤ n := le_trans (Nat.mul_le_mul_right _ hs) hh
  calc
    _ = n*(n.sqrt*(6*(n+7))+6) := by ring
    _ < n*(n.sqrt*(7*n)) := Nat.mul_lt_mul_of_pos_left
      (by have := Nat.mul_le_mul_left n.sqrt (show 6*(n+7)+1≤7*n by omega)
          rw [Nat.mul_add,Nat.mul_one] at this
          omega) (by omega)
    _ = n*((7*n.sqrt)*n) := by ring
    _ ≤ n*(n*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ u)
    _ = _ := by ring

set_option maxHeartbeats 12000000 in
private theorem small : ∀ k : Fin 49,
    3≤k.val → time k.val k.val.sqrt + k.val < testTime k.val := by decide +kernel

/-- Strict speedup measured from a prepared trial input, with no cost charged
for relocating the separator. At n=2 the two inputs coincide. -/
theorem margin (hn : 3≤n) : time n n.sqrt + n < testTime n := by
  by_cases h : n<49
  · exact small ⟨n,h⟩ hn
  have g := growth (n:=n) (by omega)
  have x := asymptotic (n:=n) (by omega)
  omega

theorem faster (hn : 3≤n) : time n n.sqrt < testTime n := by
  have := margin hn
  omega

end TM17.Next.Range
#print axioms TM17.Next.Range.upper
#print axioms TM17.Next.Range.lower
#print axioms TM17.Next.Range.margin
#print axioms TM17.Next.Range.faster
