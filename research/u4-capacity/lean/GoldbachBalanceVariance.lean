import GoldbachBalanceLocal

/-!
# Local mean, variance and bounded exponential averages
-/

namespace BalanceVariance
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open BalanceLocal

theorem sum_avg {p : ℕ} (hp : p.Prime) (f : ℕ → ℝ) :
    ∑ _r ∈ units p, avg p f = ∑ r ∈ units p, f r := by
  rw [sum_const,nsmul_eq_mul,count hp,avg,mul_div_cancel₀ _ (gt hp).ne']

theorem zero {p : ℕ} (hp : p.Prime) (U : Finset ℕ) :
    ∑ r ∈ units p, centered U p r = 0 := by
  rw [show centered U p = fun r => raw U p r - avg p (raw U p) from rfl,
    sum_sub_distrib,sum_avg hp,sub_self]

theorem bound {p : ℕ} (hp : p.Prime) (U : Finset ℕ) :
    ∑ r ∈ units p, (centered U p r)^2 ≤ ((p:ℝ)-1) * energy U p := by
  let a := avg p (raw U p)
  have he (r : ℕ) (_ : r ∈ units p) :
      (centered U p r)^2 = (raw U p r)^2 - 2*a*centered U p r - a^2 := by
    change (raw U p r-a)^2 = (raw U p r)^2 - 2*a*(raw U p r-a) - a^2
    ring
  have h₁ := sum_le_sum (s:=units p) fun r _ => square_le (nn U p r) (target_pos hp)
  rw [← mul_sum,target,inv_mul_le_iff₀ (gt hp)] at h₁
  rw [sum_congr rfl he,sum_sub_distrib,sum_sub_distrib,← mul_sum,zero hp,mul_zero,sub_zero]
  exact (sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _)).trans h₁

theorem mgf {p : ℕ} (hp : p.Prime) (U : Finset ℕ) {a : ℝ} (ha : |a| ≤ 1/2) :
    ∑ r ∈ units p, exp (a*centered U p r) ≤
      ((p:ℝ)-1) * (1 + a^2 * energy U p) := by
  have h (r : ℕ) (_ : r ∈ units p) :
      exp (a*centered U p r) ≤ 1 + a*centered U p r + a^2 * (centered U p r)^2 := by
    have hs : |a*centered U p r| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul ha (size_bound hp U r) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have hx := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hs)).2
    rw [mul_pow] at hx
    linarith
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,zero hp,sum_const,nsmul_eq_mul,count hp]
  linarith only [mul_le_mul_of_nonneg_left (bound hp U) (sq_nonneg a)]

theorem dual_avg {p : ℕ} (_hp : p.Prime) (U : Finset ℕ) :
    (∑ r ∈ units p, observed U p r * raw U p r) - avg p (raw U p) = energy U p := by
  rw [avg,div_eq_inv_mul, mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [← sub_mul]
  exact dual _ _

end
end BalanceVariance
