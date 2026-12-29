import Numbered
/-! A unary record of the least counterexample, measured from the head.
The proof uses the output method of R96, with different coordinates. -/
set_option autoImplicit false
namespace TM16.Bridge
open ZeroStart S

def output (n : ℕ) : Frame :=
  (Q, fun j : ℤ => decide (2 - (n:ℤ) ≤ j ∧ j ≤ 1))

theorem stripCells (k i : ℕ) :
    (pad true k [false,false,false,false]).getD i false=true ↔ i<k := by
  induction k generalizing i with
  | zero =>
    have a := SameBits.zeros 4 i
    change [false,false,false,false].getD i false=false at a
    change [false,false,false,false].getD i false=true ↔ _
    rw [a]
    simp
  | succ k ih =>
    rw [pad_s]
    cases i with
    | zero => exact iff_of_true rfl (by omega)
    | succ i => simpa using ih i

theorem shape {n : ℕ} (big : 8 ≤ n) : terminal n=output n := by
  refine Prod.ext rfl ?_
  funext j
  apply Bool.eq_iff_iff.mpr
  change (terminal n).2 j=true ↔ decide (2 - (n:ℤ) ≤ j ∧ j ≤ 1)=true
  rw [decide_eq_true_eq]
  cases j with
  | negSucc i =>
    change (pad true (n-3+1) [false,false,false,false]).getD i false=true ↔ _
    rw [stripCells]
    omega
  | ofNat i =>
    rw [show Int.ofNat i=(i:ℤ) from rfl]
    match i with
    | 0 => exact iff_of_true rfl (by omega)
    | 1 => exact iff_of_true rfl (by omega)
    | i+2 =>
      change [false,false].getD i false=true ↔ _
      have a := SameBits.zeros 2 i
      change [false,false].getD i false=false at a
      rw [a]
      exact iff_of_false (by decide) (by omega)

theorem unique {m n : ℕ} (a : 8 ≤ m) (b : 8 ≤ n) (e : output m=output n) : m=n := by
  have eq (j : ℤ) : (2-(m:ℤ) ≤ j ∧ j ≤ 1) ↔ (2-(n:ℤ) ≤ j ∧ j ≤ 1) := by
    have h := congrArg (fun x : Frame => x.2 j) e
    change decide (2-(m:ℤ) ≤ j ∧ j ≤ 1) = decide (2-(n:ℤ) ≤ j ∧ j ≤ 1) at h
    rwa [decide_eq_decide] at h
  have h := eq (2-(m:ℤ))
  have g := eq (2-(n:ℤ))
  omega

theorem decode {t : ℕ} (a : First t) :
    ∃ n, Least n ∧ trace t=some (output n) ∧ n^2+908 ≤ 4*t := by
  obtain ⟨n,b,e,c⟩ := firstOutput a
  exact ⟨n,b,by rwa [←shape (small b.1)],c⟩

theorem exactly {n : ℕ} (big : 8 ≤ n) :
    (∃ t, First t ∧ trace t=some (output n)) ↔ Least n := by
  constructor
  · rintro ⟨t,a,e⟩
    obtain ⟨m,b,h,_⟩ := decode a
    rw [h] at e
    rwa [unique big (small b.1) (Option.some.inj e).symm]
  intro b
  obtain ⟨t,hit⟩ := signalGoal.1.mpr ⟨n,b.1⟩
  obtain ⟨k,_,start⟩ := earlier hit
  obtain ⟨m,bm,e,_⟩ := decode start
  have eq := Nat.le_antisymm (b.2 m bm.1) (bm.2 n b.1)
  exact ⟨k,start,by rw [eq,e]⟩

theorem numberedOutput {t : ℕ} (a : Seen t) (b : ∀ j,j<t → ¬Seen j) :
    ∃ n, Least n ∧ run16 t=some (15,fun j : ℤ => decide (2-(n:ℤ) ≤ j ∧ j ≤ 1)) ∧
      n^2+908 ≤ 4*t := by
  obtain ⟨n,bad,e,c⟩ := decode (t:=t) ⟨(same t).mp a,fun j h u => b j h ((same j).mpr u)⟩
  exact ⟨n,bad,by rw [rawRun,e];rfl,c⟩
end TM16.Bridge
#print axioms TM16.Bridge.shape
#print axioms TM16.Bridge.exactly
#print axioms TM16.Bridge.numberedOutput
