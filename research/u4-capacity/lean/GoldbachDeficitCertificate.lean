import GoldbachDeficitFamily

/-!
# A sufficient criterion for the U4 scale using the sum of discounted row costs
-/

namespace DeficitCertificate
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open DeficitFamily DeficitRow DeficitRate PairedAsymptotic

def constant (C : ℝ) := coefficient C + 10

theorem pos {C : ℝ} (hc : 0 ≤ C) : 0 < constant C := by
  exact add_pos (DeficitRate.positive hc) (by norm_num)

theorem target {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ (I : Finset ℕ) (m : ℕ → ℕ) (U : ℕ → Finset ℕ), admissible N D A I m U →
    ∀ w : ℕ → ℝ, (∀ i ∈ I, 0 ≤ w i) → (∀ n, load I U w n ≤ (log (log N))^2) →
    bill N I m U w ≤ log (log N) / log N →
      ∑ i ∈ I, w i * ((U i).card:ℝ) ≤ constant C * scale N := by
  filter_upwards [family (ι:=ℕ) hc,ProfileSquares.asymptotics] with N hf h
  intro D A hs ht I m U hu w hw hh hb
  have hl := zero_lt_one.trans_le h.2.1
  have hll := zero_lt_one.trans_le h.2.2.1
  have hn := DeficitRate.positive hc
  have hx : 0 ≤ coefficient C * CapacityUpper.sizeScale N := by
    unfold CapacityUpper.sizeScale
    positivity
  have he := (scales h.2.1 h.2.2.1).2.2
  refine (hf D A hs ht I m U hu w hw _ (sq_nonneg _) (fun n _ => hh n)).trans
    ((add_le_add (mul_le_mul_of_nonneg_left hb hx) le_rfl).trans_eq ?_)
  rw [mul_assoc (coefficient C),he,constant,add_mul]
  unfold scale SliceTail.err
  field_simp

def affordable (N : ℕ) (T : Finset ℕ) : Prop :=
  ∃ (I : Finset ℕ) (m : ℕ → ℕ) (U : ℕ → Finset ℕ) (w : ℕ → ℝ),
    (∀ i ∈ I, U i ⊆ T ∧ permitted N (m i) ∧ ∃ r, ∀ n ∈ U i, n % m i = r) ∧
    (∀ i ∈ I, 0 ≤ w i) ∧ (∀ n, load I U w n ≤ (log (log N))^2) ∧
    bill N I m U w ≤ log (log N) / log N ∧
    (T.card:ℝ) ≤ 2 * ∑ i ∈ I, w i * ((U i).card:ℝ)

theorem sharp {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ T : Finset ℕ, T ⊆ D ∨ T ⊆ A → affordable N T →
      (T.card:ℝ) ≤ 2 * constant C * scale N := by
  filter_upwards [target hc] with N hh
  intro D A hs ht T hT ha
  obtain ⟨I,m,U,w,hu,hw,h₁,h₂,h₃⟩ := ha
  have h₄ : admissible N D A I m U := by
    intro i hi
    obtain ⟨hU,h⟩ := hu i hi
    exact ⟨hT.imp (hU.trans ·) (hU.trans ·),h⟩
  linarith only [h₃,hh D A hs ht I m U h₄ w hw h₁ h₂]

theorem cover {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ (I : Finset ℕ) (m : ℕ → ℕ) (U : ℕ → Finset ℕ), admissible N D A I m U →
    ∀ w : ℕ → ℝ, (∀ i ∈ I, 0 ≤ w i) → (∀ n, load I U w n ≤ (log (log N))^2) →
    bill N I m U w ≤ log (log N) / log N →
    ∀ S : Finset ℕ, (∀ n ∈ S, 1 ≤ load I U w n) → (S.card:ℝ) ≤ constant C * scale N := by
  filter_upwards [target hc] with N hh
  intro D A hs ht I m U hu w hw h₁ h₂ S hS
  exact (covered hw hS).trans (hh D A hs ht I m U hu w hw h₁ h₂)

end
end DeficitCertificate
