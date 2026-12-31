import GoldbachMaskError

/-!
# The transfer depth leaves room for an independent modulus
-/

namespace MaskDepth
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open AvoidScale ExplicitCertificates

def trunc (N : ℕ) := ⌊21 * log (log N)⌋₊

theorem saving {N : ℕ} (hl : 1 ≤ log N) (hll : 8 ≤ log (log N)) :
    (log N)^14 ≤ (2:ℝ)^trunc N := by
  have h₁ := zero_lt_one.trans_le hl
  have h : 21 * log (log N) < (trunc N:ℝ) + 1 := Nat.lt_floor_add_one _
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  norm_num
  linarith only [h,hll,mul_le_mul_of_nonneg_left (show (69:ℝ)/100 ≤ log 2 by
    linarith only [Real.log_two_gt_d9]) (Nat.cast_nonneg (trunc N))]

theorem depth_bound {N m : ℕ} (hl : 192 ≤ log N) (hll : 1 ≤ log (log N))
    (hm : m ≤ cutoff N ^ 8) : (m:ℝ) * width N ^ trunc N ≤ (level N:ℝ)^6 := by
  have h₀ : 0 < log N := by linarith
  have h₁ := zero_lt_one.trans_le hll
  have h₂ : 1 ≤ (level N:ℝ) := by exact_mod_cast (positives hll).1
  have h₃ : exp (log N / 16) / exp 1 ≤ level N := by
    rw [div_le_iff₀ (exp_pos _)]
    have h₄ : exp (log N / 16) < (level N:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [h₂,h₄,mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1)
      (zero_le_one.trans h₂)]
  have h₄ : (m:ℝ) ≤ exp (log N/512)^8 := by
    refine (Nat.cast_le (α:=ℝ) |>.mpr hm).trans ?_
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (exp_pos _).le) _
  have ht : (trunc N:ℝ) ≤ 21 * log (log N) := Nat.floor_le (by positivity)
  apply le_trans (mul_le_mul_of_nonneg_right h₄ (by unfold width; positivity))
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h₃ 6)
  rw [width,← Real.exp_nat_mul,← Real.exp_nat_mul,← exp_add,← exp_sub,
    ← Real.exp_nat_mul,exp_le_exp]
  push_cast
  have h₅ : (trunc N:ℝ) * (log N / (64*log (log N))) ≤ 21 * log N/64 := by
    refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq ?_
    field_simp
  linarith

end
end MaskDepth
