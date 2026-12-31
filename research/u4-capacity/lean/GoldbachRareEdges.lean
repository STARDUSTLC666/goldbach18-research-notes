import GoldbachRareMix

/-!
# Counting shifts for which many differences avoid every selected prime
-/

namespace RareEdges
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve PairedBound PairedAsymptotic
open scoped Classical Topology
noncomputable section

open PrimeFamilies RareKernel RareCoeff RareExpansion RareSpectral RareMix
  ProductWeights BalanceMask

def survive (P : Finset ℕ) (x y : ℕ) := ∀ p ∈ P, x % p ≠ y % p
def neighbors (P D : Finset ℕ) (y : ℕ) := D.filter fun x => survive P x y
def indicator (D : Finset ℕ) (x : ℕ) : ℝ := if x ∈ D then 1 else 0

theorem survivor {P : Finset ℕ} {x y : ℕ} (h : survive P x y) (z : ℕ) :
    linear P z x y = share P zeros z := by
  refine sum_congr rfl fun I _ => prod_congr rfl fun p hp => ?_
  by_cases hi : p ∈ I <;> simp [atom,wave,h p hp,hi,zeros,AvoidRows.freq,r,one_div]

theorem sum_indicator {N : ℕ} {D : Finset ℕ} (hd : D ⊆ range N) :
    ∑ x ∈ range N, indicator D x = D.card := by
  simp [indicator,inter_eq_right.mpr hd]

theorem edge_bound {N z : ℕ} {P D E : Finset ℕ} {Y : ℝ}
    (hg : good P) (hy : 3 ≤ Y) (hp : ∀ p ∈ P, Y ≤ p)
    (hq : ((z^2:ℕ):ℝ)^4 ≤ N) (hz : 1/2 ≤ share P zeros z)
    (hd : D ⊆ range N) (he : E ⊆ range N) :
    ∑ y ∈ E, ((neighbors P D y).card:ℝ) ≤
      4 * AvoidRows.density P zeros * D.card * E.card + 72 * (N:ℝ)^2 / Y := by
  have hu (T : Finset ℕ) (n : ℕ) : |indicator T n| ≤ 1 := by
    unfold indicator
    split <;> norm_num
  have hh := mixing hg hy hp hq (hu D) (hu E)
  rw [sum_indicator hd,sum_indicator he] at hh
  have hm := (le_abs_self _).trans (constant_bound hg z)
  have h₀ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm
    (Nat.cast_nonneg (α:=ℝ) D.card)) (Nat.cast_nonneg (α:=ℝ) E.card)
  have heq : cross N P z (indicator D) (indicator E) =
      ∑ y ∈ E, ∑ x ∈ D, (linear P z x y)^2 := by
    unfold cross
    simp only [indicator,ite_mul,one_mul,zero_mul,Finset.sum_ite_irrel,sum_const_zero,
      sum_ite_mem,inter_eq_right.mpr hd,inter_eq_right.mpr he]
  have hl (y : ℕ) (_ : y ∈ E) :
      ((neighbors P D y).card:ℝ) ≤ 4 * ∑ x ∈ D, (linear P z x y)^2 := by
    rw [← mul_one ((neighbors P D y).card:ℝ),← nsmul_eq_mul,← sum_const,mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show neighbors P D y ⊆ D from
      filter_subset _ _) (fun _ _ _ => by positivity))
    refine sum_le_sum fun x hx => ?_
    rw [survivor (mem_filter.mp hx).2]
    nlinarith only [hz,sq_nonneg (share P zeros z - 1/2)]
  have h₁ := sum_le_sum hl
  rw [← mul_sum,← heq] at h₁
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [h₁,hh,h₀]

end
end RareEdges
