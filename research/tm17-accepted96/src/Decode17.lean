import LeastOutput
/-! The unique terminal picture records the least bad even number.
Coordinates are measured from the terminal head. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace TM17.RowClock
open ZeroStart ZeroStart.Glory

def output (n : ℕ) : Whole := (14, fun j : ℤ => decide (2 ≤ j ∧ j < (n:ℤ)))

theorem cellsAfter (k i : ℕ) :
    (pad true k [false,false,false]).getD i false=true ↔ i<k := by
  induction k generalizing i with
  | zero =>
    have a := SameBits.zeros 3 i
    change [false,false,false].getD i false=false at a
    change [false,false,false].getD i false=true ↔ _
    rw [a]
    simp
  | succ k ih =>
    rw [pad_s]
    cases i with
    | zero => exact iff_of_true rfl (by omega)
    | succ i => simpa using ih i

theorem shape {n : ℕ} (big : 4 ≤ n) : failure n=output n := by
  refine Prod.ext rfl ?_
  funext j
  apply Bool.eq_iff_iff.mpr
  change (failure n).2 j=true ↔ decide (2 ≤ j ∧ j < (n:ℤ))=true
  rw [decide_eq_true_eq]
  cases j with
  | negSucc i =>
    change [false,false,false].getD i false=true ↔ _
    have a := SameBits.zeros 3 i
    change [false,false,false].getD i false=false at a
    rw [a]
    exact iff_of_false (by decide) (by omega)
  | ofNat i =>
    rw [show Int.ofNat i=(i:ℤ) from rfl]
    match i with
    | 0 => exact iff_of_false (show ¬(false=true) by decide) (by omega)
    | 1 => exact iff_of_false (show ¬(false=true) by decide) (by omega)
    | i+2 =>
      change (pad true (n-3+1) [false,false,false]).getD i false=true ↔ _
      rw [cellsAfter]
      omega

theorem decode {t : ℕ} {y : Whole} (hit : trace t=some y) (stop : f y=none) :
    ∃ n, Least n ∧ y=output n ∧ n^2 + 672 ≤ 4*t := by
  obtain ⟨n,b,h,time⟩ := leastHalt (t:=t) ⟨y,hit,stop⟩
  exact ⟨n,b,(Option.some.inj (hit.symm.trans h)).trans (shape b.1.1),time⟩

theorem outputStop (n : ℕ) : f (output n)=none := by
  rfl

theorem unique {m n : ℕ} (a : 4 ≤ m) (b : 4 ≤ n) (e : output m=output n) : m=n := by
  have eq (j : ℤ) : (2 ≤ j ∧ j < (m:ℤ)) ↔ (2 ≤ j ∧ j < (n:ℤ)) := by
    have h := congrArg (fun x : Whole => x.2 j) e
    change decide (2 ≤ j ∧ j < (m:ℤ)) = decide (2 ≤ j ∧ j < (n:ℤ)) at h
    rw [decide_eq_decide] at h
    exact h
  have h := eq m
  have g := eq n
  omega

theorem exactly {n : ℕ} (big : 4 ≤ n) :
    (∃ t, trace t=some (output n)) ↔ Least n := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨m,b,e,_⟩ := decode h (outputStop n)
    rwa [unique big b.1.1 e]
  intro b
  obtain ⟨t,stop⟩ := certified.1.mpr ⟨n,b.1⟩
  obtain ⟨m,bm,eq,_⟩ := leastHalt (t:=t) stop
  have e := Nat.le_antisymm (b.2 m bm.1) (bm.2 n b.1)
  exact ⟨t,by rw [e,←shape bm.1.1,eq]⟩

end TM17.RowClock
#print axioms TM17.RowClock.shape
#print axioms TM17.RowClock.decode
#print axioms TM17.RowClock.exactly
