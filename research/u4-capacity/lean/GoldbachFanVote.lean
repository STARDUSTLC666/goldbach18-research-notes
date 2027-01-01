import GoldbachFanResidue

/-!
# Arbitrary probability weights on all tested moduli, with the complement profile when available
-/

namespace FanVote
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanResidue RootPacking RootLengths ProfileDivisors TileCommon

def label (N q x : ℕ) :=
  Nat.pair (x % q) (if LongProfile.allowed N q then part N (N-x) else 0)

def weights (N : ℕ) (w : ℕ → ℝ) :=
  (∀ q ∈ moduli N, 0 ≤ w q) ∧ ∑ q ∈ moduli N, w q = 1

def score (N : ℕ) (w : ℕ → ℝ) (Z : ℕ → Finset ℕ) (x : ℕ) :=
  ∑ q ∈ moduli N, if label N q x ∈ Z q then w q else 0

def low (N : ℕ) (w : ℕ → ℝ) (Z : ℕ → Finset ℕ) (x : ℕ) :=
  log N * score N w Z x < 1

variable {C : ℝ} {N : ℕ} {D A : Finset ℕ} {P : Family} {w : ℕ → ℝ}

theorem same (hp : packed C N D A P) {q : ℕ} (hq : q ∈ moduli N)
    (e : ℕ × ℕ) (he : e ∈ P q) : label N q e.1 = label N q e.2 := by
  obtain ⟨_,_,hr,ht⟩ := (hp.2 q hq).1.2.2 e he
  unfold label
  rw [show e.1 % q = e.2 % q from hr]
  by_cases h : LongProfile.allowed N q
  · rw [ite_eq_left h,ite_eq_left h,ht h]
  rw [ite_eq_right h,ite_eq_right h]

theorem bound (hs : Shape N D A) (hp : packed C N D A P)
    (hw : weights N w) (Z : ℕ → Finset ℕ) {E : ℝ}
    (hZ : ∀ q ∈ moduli N, ((selected (label N q) (Z q) D).card:ℝ) ≤ E) :
    ((A.filter fun x => ¬ low N w Z x).card:ℝ) ≤ log N * (E + error N) := by
  let B := A.filter fun x => ¬ low N w Z x
  have hb : (B.card:ℝ) ≤ log N * ∑ x ∈ B, score N w Z x := by
    rw [mul_sum]
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      (sum_le_sum (s:=B) (fun x hx => le_of_not_gt (mem_filter.mp hx).2 :
        ∀ x ∈ B, 1 ≤ log N * score N w Z x))
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (log_natCast_nonneg _))
  have hc (q : ℕ) (hq : q ∈ moduli N) :
      (∑ x ∈ B, if label N q x ∈ Z q then w q else 0) ≤ w q * (E + error N) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (hw.1 q hq)
    have hi : selected (label N q) (Z q) B ⊆ selected (label N q) (Z q) A :=
      filter_subset_filter _ (filter_subset _ _)
    exact (Nat.cast_le.mpr (card_le_card hi)).trans
      ((FanResidue.single hs hp hq _ (same hp hq) _).trans (add_le_add (hZ q hq) le_rfl))
  unfold score
  rw [sum_comm]
  exact (sum_le_sum hc).trans_eq (by rw [← sum_mul,hw.2,one_mul])

theorem uniform {I : Finset ℕ} (hi : I ⊆ moduli N) (hne : I.Nonempty) :
    weights N (fun q => if q ∈ I then 1/(I.card:ℝ) else 0) := by
  refine ⟨fun q _ => by dsimp only; split <;> positivity,?_⟩
  rw [← sum_filter,show ((moduli N).filter fun q => q ∈ I) = I from
    by ext q; simp only [mem_filter,and_iff_right_iff_imp];exact fun h => hi h,
    sum_const,nsmul_eq_mul]
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hne)
  field_simp

end
end FanVote
