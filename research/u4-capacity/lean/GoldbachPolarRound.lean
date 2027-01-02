import GoldbachPolarDescent
import GoldbachPolarPotential

/-!
# Simultaneous error bounds under exact cardinality
-/

namespace PolarRound
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open PolarStep PolarDescent PolarPotential

variable {N K : ℕ} {U : Finset ℕ} {F : Finset (ℕ → ℝ)} {x y : ℕ → ℝ} {l : ℝ}

theorem directions (hl : 0 < l) (hs : 16*l ≤ 1) (hf : ∀ f ∈ F, ∀ k, |f k| ≤ 1)
    (x : ℕ → ℝ) : eitherWay N U (phi U F l x) := by
  intro y hy i hi j hj hn
  rcases le_total (derivative U F l x y i j) 0 with ha|ha
  · exact Or.inl (down hl hs hf hy hi hj hn ha)
  right
  exact down hl hs hf hy hj hi hn.symm (by rw [PolarPotential.reverse];exact neg_nonpos.mpr ha)

theorem zero (hy : integralOn U y) : variance U y = 0 := by
  refine sum_eq_zero fun i hi => ?_
  rcases hy i hi with h|h <;> simp [h]

theorem realize (hl : 0 < l) (hs : 16*l ≤ 1) (hf : ∀ f ∈ F, ∀ k, |f k| ≤ 1)
    (ha : ∀ k ∈ U, k+k ≠ N) (h : Valid N U x) (hw : weight U x = K) :
    ∃ y, Valid N U y ∧ weight U y = K ∧ integralOn U y ∧
      ∀ f ∈ F, l*(testSum U y f - testSum U x f) ≤ log F.card + 8*l^2*K := by
  obtain ⟨y,hy,hk,hi,hp⟩ := finish ha (directions hl hs hf x) h hw
  refine ⟨y,hy,hk,hi,fun f he => ?_⟩
  have h₀ : 0 < (F.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨f,he⟩)
  have h₁ : term U l x y f ≤ phi U F l x y :=
    single_le_sum (f:=term U l x y) (fun _ _ => (exp_pos _).le) he
  have h₂ : phi U F l x x = (F.card:ℝ) * exp (8*l^2*variance U x) := by
    simp [phi,term]
  have hn := h₁.trans (hp.trans_eq h₂)
  rw [term,zero hi,mul_zero,add_zero] at hn
  apply exp_le_exp.mp
  rw [Real.exp_add,exp_log h₀]
  exact hn.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ((vary_le h).trans_eq hw) (by positivity))) h₀.le)

theorem select (hi : integralOn U x) (f : ℕ → ℝ) :
    testSum U x f = ∑ i ∈ picked U x, f i := by
  rw [picked,sum_filter]
  refine sum_congr rfl fun i h => ?_
  rcases hi i h with h|h <;> simp [h]

theorem size (hi : integralOn U x) : weight U x = ((picked U x).card:ℝ) := by
  simpa [weight,testSum] using select hi (fun _ => 1)

theorem separate (h : Valid N U x) :
    ∀ i ∈ picked U x, ∀ j ∈ picked U x, i+j ≠ N := by
  intro i hi j hj he
  obtain ⟨hu,hi⟩ := mem_filter.mp hi
  obtain ⟨hv,hj⟩ := mem_filter.mp hj
  linarith only [hi,hj,h.2 _ hu _ hv he]

end
end PolarRound
