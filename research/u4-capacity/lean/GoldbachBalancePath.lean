import GoldbachBalanceChain

/-!
# An exceptional prime set independent of the time along a decreasing path
-/

namespace BalancePath
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open BalanceScale BalanceLevels PairedAsymptotic BalanceVariation BalanceTail
  BalanceRobust BalanceChain DeficitBudget

def allowance (N : ℕ) (δ : ℝ) := (3 * log (log N) / δ + 1) * (2 * threshold N)
def uniform (N : ℕ) (δ : ℝ) (X : ℕ → Finset ℕ) (p : ℕ) :=
  ∀ i, variation (X i) p < 2 * δ + 1 / log N

theorem trajectory {N m : ℕ} {δ : ℝ} {X : ℕ → Finset ℕ} (h : Ready N) (hd : 0 < δ)
    (hx : Antitone X) (hu : ∀ i, scale N < (X i).card ∧ (X i).card ≤ N)
    (ht : ∀ i, distance N m (X i) < 2 * threshold N) :
    ∃ F ⊆ small N m, F.card * δ^2 ≤ allowance N δ ∧
      ∀ p ∈ small N m, p ∉ F → uniform N δ X p := by
  obtain ⟨f,hf⟩ := cover h hd hx hu
  let E := fun p => ∑ b ∈ bins N δ, (excess N (X (f b)) p)^2
  let F := (small N m).filter fun p => δ^2 ≤ E p
  have hi : F ⊆ small N m := filter_subset _ _
  refine ⟨F,hi,?_,?_⟩
  · have h₀ : 0 ≤ 2 * threshold N :=
      (sum_nonneg fun _ _ => sq_nonneg _).trans (ht 0).le
    have h₁ : ∑ _ ∈ F, δ^2 ≤ ∑ p ∈ small N m, E p :=
      (sum_le_sum (fun p hp => (mem_filter.mp hp).2 : ∀ p ∈ F, δ^2 ≤ E p)).trans
        (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _))
    unfold E at h₁
    rw [sum_const,nsmul_eq_mul,sum_comm] at h₁
    refine h₁.trans ((sum_le_sum (fun b (_ : b ∈ bins N δ) => (ht (f b)).le)).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (BalanceScale.size h hd) h₀
  intro p hp he i
  obtain ⟨b,hb,hv⟩ := hf i
  have h₁ : E p < δ^2 := lt_of_not_ge fun h' => he (mem_filter.mpr ⟨hp,h'⟩)
  have h₂ : (excess N (X (f b)) p)^2 < δ^2 :=
    lt_of_le_of_lt (single_le_sum (f:=fun a => (excess N (X (f a)) p)^2)
      (fun _ _ => sq_nonneg _) hb) h₁
  have h₃ : excess N (X (f b)) p < δ := by nlinarith only [hd,h₂]
  have h₄ : variation (X (f b)) p - 1 / log N < δ := lt_of_le_of_lt (le_max_left _ _) h₃
  linarith only [h₄,hv p (BalanceTune.primes _ _ _ hp)]

end
end BalancePath
