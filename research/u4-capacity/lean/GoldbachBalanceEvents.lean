import GoldbachBalancePath

/-!
# Simultaneous control of any chosen set of residue classes
-/

namespace BalanceEvents
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open BalanceVariation BalanceLocal
open ProductScarce (size)

def mass (U : Finset ℕ) (p : ℕ) (R : Finset ℕ) :=
  ((U.filter fun n => n % p ∈ R).card:ℝ) / U.card

theorem count (U : Finset ℕ) (p : ℕ) (R : Finset ℕ) :
    ∑ r ∈ R, observed U p r = mass U p R := by
  let T := U.filter fun n => n % p ∈ R
  have hi : ∀ n ∈ T, n % p ∈ R := fun _ hn => (mem_filter.mp hn).2
  have hh := sum_fiberwise_of_maps_to (g:=fun n => n % p) hi (fun _ => (1:ℝ))
  have he (r : ℕ) (hr : r ∈ R) :
      (∑ _ ∈ T.filter (fun n => n % p = r), (1:ℝ)) = size U (p,r) := by
    have hs : T.filter (fun n => n % p = r) = FreeCoverage.row p U r := by
      ext n
      simp only [T,FreeCoverage.row,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hr⟩,h.2⟩⟩
    rw [hs,sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,mul_one] at hh
  unfold observed
  rw [← sum_div,hh]
  rfl

theorem total (U : Finset ℕ) (p : ℕ) :
    ∑ r ∈ units p, observed U p r ≤ 1 := by
  rcases eq_empty_or_nonempty U with he|he
  · simp [count,he,mass]
  rw [count,mass,div_le_one (Nat.cast_pos.mpr (card_pos.mpr he))]
  exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))

theorem lower (U : Finset ℕ) {p : ℕ} {R : Finset ℕ} (hr : R ⊆ units p) :
    (∑ _ ∈ R, target p) - (∑ r ∈ R, observed U p r) ≤ variation U p := by
  rw [← sum_sub_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun r => shortfall (observed U p r) (target p))
    hr (fun _ _ _ => le_max_right _ _))
  exact sum_le_sum fun _ _ => le_max_left _ _

theorem bound (U : Finset ℕ) {p : ℕ} (hp : p.Prime) {R : Finset ℕ} (hr : R ⊆ units p) :
    |mass U p R - R.card / ((p:ℝ)-1)| ≤ variation U p := by
  have h₀ : (R.card:ℝ) / ((p:ℝ)-1) = ∑ _ ∈ R, target p := by
    rw [sum_const,nsmul_eq_mul,target,div_eq_mul_inv]
  rw [← count,h₀,abs_sub_le_iff]
  refine ⟨?_,lower U hr⟩
  have h₁ := total U p
  have h₂ := target_sum hp
  rw [← sum_sdiff hr] at h₁ h₂
  linarith only [h₁,h₂,lower U (show units p \ R ⊆ units p from sdiff_subset)]

end
end BalanceEvents
