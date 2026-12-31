import GoldbachProductBand

/-!
# Charging interval and character errors once in a progression
-/

namespace ProductCosts
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open PairedAsymptotic ProductSeries ProductTransfer
open MarkedUniform (levelZ)

def factor (C : ℝ) := 6*(2*(C+264)+12)
def volume (N : ℕ) := (N:ℝ) * log (log N) / log N

theorem charge {C : ℝ} {N m z : ℕ} (hc : 0 ≤ C)
    (hl : 1 ≤ log N) (hm : 1 ≤ m) (hx : m ≤ level N ^ 2) (hz : z^2 ≤ level N)
    (ho : (level N:ℝ)^6 * (tolerance C N + 1) ≤ 2 * SliceTail.err N) :
    ((z^2:ℕ):ℝ)*((m*z^2:ℕ):ℝ)*(tolerance C N+1) ≤ 2 * SliceTail.err N / m ∧
    sqrt N * (((z^2:ℕ):ℝ)*((m*z^2:ℕ):ℝ)) ≤ 2 * SliceTail.err N / m := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have ht : sqrt N ≤ tolerance C N + 1 := (le_mul_of_one_le_right (sqrt_nonneg _)
    (Real.one_le_rpow hl hc)).trans (le_add_of_nonneg_right zero_le_one)
  have h : ((z^2:ℕ):ℝ)*((m*z^2:ℕ):ℝ)*(tolerance C N+1) ≤ 2 * SliceTail.err N / m := by
    rw [le_div_iff₀' hp,← mul_assoc]
    refine le_trans ?_ ho
    apply mul_le_mul_of_nonneg_right _ ((sqrt_nonneg _).trans ht)
    have h₁ : (m:ℝ) ≤ (level N:ℝ)^2 := by exact_mod_cast hx
    have h₂ : ((z^2:ℕ):ℝ) ≤ level N := Nat.cast_le.mpr hz
    rw [Nat.cast_mul]
    refine le_trans ?_ (show (level N:ℝ)^2 * ((level N:ℝ)*((level N:ℝ)^2 * level N)) =
        (level N:ℝ)^6 by ring).le
    gcongr
  refine ⟨h,le_trans ?_ h⟩
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

theorem main {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop,
      (level N:ℝ)^4 ≤ lower (C+264) N ∧ lower (C+264) N ≤ sqrt N ∧
      log N / 3 ≤ log (lower (C+264) N) ∧
      (6*(N:ℝ)/log N)*PrimeBand.weight (lower (C+264) N) (sqrt N) ≤ factor C * volume N := by
  let U := C+264
  have hU : 0 ≤ U := by unfold U; positivity
  obtain ⟨K,_,hband⟩ := PrimeBand.weight_bounds
  filter_upwards [ProfileSquares.asymptotics,
    eventually_gt_atTop 1,scale_bound U,CapacityUpper.lower_wide U,
    (CapacityUpper.lower_grows U).eventually (eventually_ge_atTop K)] with N h hn hb hwide hy
  have hN : (1:ℝ) < N := by exact_mod_cast hn
  have hy' := (price hU h.2.1 hN.le).1
  have hw := (hband _ hy _ hy').2
  rw [CapacityUpper.log_lower hN,Real.log_sqrt (Nat.cast_nonneg _)] at hw
  have hweight : PrimeBand.weight (lower U N) (Real.sqrt N) ≤
      (2*U+12) * Real.log (Real.log N) := by linarith
  refine ⟨wide_cut hU h.2.1 (level_power h.1) hb,hy',hwide,?_⟩
  refine (mul_le_mul_of_nonneg_left hweight (div_nonneg (by positivity)
    (Real.log_natCast_nonneg _))).trans_eq ?_
  unfold factor volume U
  ring

end
end ProductCosts
