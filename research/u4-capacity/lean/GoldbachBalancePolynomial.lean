import GoldbachBalanceSignal

/-!
# An even polynomial with a global tangent and a two-sided exponential envelope
-/

namespace BalancePolynomial
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open BalanceSignal PrimeFamilies

def lift (k : ℕ) (x : ℝ) := (1 + x/k)^k

theorem nonnegative {k : ℕ} (he : Even k) (x : ℝ) : 0 ≤ lift k x :=
  he.pow_nonneg _

theorem upper {k : ℕ} (hk : 0 < k) (x : ℝ) :
    lift k x ≤ exp x + exp (-x) := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  have h : |1+x/k| ≤ exp (|x|/k) := by
    have he := abs_add_le 1 (x/k)
    rw [abs_one,abs_div,abs_of_pos hp] at he
    exact he.trans (by rw [add_comm]; exact add_one_le_exp _)
  refine (le_abs_self _).trans ?_
  rw [lift,abs_pow]
  refine (pow_le_pow_left₀ (abs_nonneg _) h k).trans ?_
  rw [← Real.exp_nat_mul,mul_div_cancel₀ _ hp.ne']
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (exp_pos _).le
  rw [abs_of_nonpos hx]
  exact le_add_of_nonneg_left (exp_pos _).le

theorem power {k : ℕ} (he : Even k) (x : ℝ) : 1 + k*x ≤ (1+x)^k := by
  rcases le_or_gt (-2) x with h|h
  · exact one_add_mul_le_pow h k
  by_cases hk : k = 0
  · simp [hk]
  have hs : 1 ≤ (k:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  exact (by nlinarith : 1 + k*x ≤ 0).trans (he.pow_nonneg _)

theorem lower {k : ℕ} {t : ℝ} (hk : 0 < k) (ht : 0 ≤ t) (ht' : t ≤ k) :
    exp (t/2) ≤ lift k t := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  have hx : 0 ≤ t/k := by positivity
  have hy := (div_le_one hp).mpr ht'
  have h₁ := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + t/k by positivity)
  have h₂ : t/k/2 ≤ 1 - (1+t/k)⁻¹ := by
    rw [le_sub_comm,inv_le_iff_one_le_mul₀ (by positivity : 0 < 1+t/k)]
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hy)]
  rw [lift,← Real.le_log_iff_exp_le (by positivity : (0:ℝ) < (1+t/k)^k),Real.log_pow]
  have h₃ := mul_le_mul_of_nonneg_left (h₂.trans h₁) hp.le
  rwa [← mul_div_assoc,mul_div_cancel₀ _ hp.ne'] at h₃

theorem tangent {k : ℕ} {t : ℝ} (he : Even k) (hk : 0 < k) (ht : 0 ≤ t) (x : ℝ) :
    lift k t * (1 + k*((x-t)/((k:ℝ)+t))) ≤ lift k x := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  refine (mul_le_mul_of_nonneg_left (power he _) (nonnegative he t)).trans_eq ?_
  rw [lift,lift,← mul_pow]
  congr 1
  have : 0 < (k:ℝ)+t := by positivity
  field_simp
  ring

theorem empirical {B U : Finset ℕ} {k : ℕ} {a t : ℝ} (he : Even k) (hk : 0 < k)
    (ht : 0 ≤ t) (ht' : t ≤ k) (htot : a * total B U = t)
    (hg : good B) (hu : ∀ n ∈ U, ∀ p ∈ B, ¬p ∣ n) :
    U.card * exp (t/2) ≤ ∑ n ∈ U, lift k (a * statistic B U n) := by
  have h := sum_le_sum fun n (_ : n ∈ U) => tangent he hk ht (a * statistic B U n)
  refine (mul_le_mul_of_nonneg_left (lower hk ht ht') (Nat.cast_nonneg _)).trans ?_
  rw [← mul_sum,sum_add_distrib,← mul_sum,← sum_div,sum_sub_distrib,← mul_sum,
    average hg hu,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    mul_left_comm a (U.card:ℝ),htot,sub_self,zero_div,mul_zero,add_zero,mul_one,mul_comm] at h
  exact h

end
end BalancePolynomial
