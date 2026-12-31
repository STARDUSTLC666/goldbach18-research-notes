import GoldbachOutliers

/-!
# A summable cost for a square divisor and all its multiplicities
-/

namespace SquarePrice
open Finset Filter Real PrimeFamilies DivisorMoments EulerBounds ClassParameters
open scoped Classical
noncomputable section

theorem tiny (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, tau n ^ k ≤ Real.sqrt n := by
  let r := PrimeOutliers.power (k*4)
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht : Tendsto (fun n : ℕ => log n ^ r / (n:ℝ)) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (isLittleO_log_rpow_rpow_atTop (r:ℝ) (show (0:ℝ)<1 by norm_num)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),hg.eventually (eventually_ge_atTop 2),
    eventually_ge_atTop 1] with n h hl hn
  change 2 ≤ log n at hl
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hr : log n ^ r ≤ (n:ℝ) := ((div_lt_one hp).mp h).le
  have hm := moment_bound (k*4) n hn
  have hu := (single_le_sum (s:=Icc 1 n) (f:=fun m => tau m ^ (k*4))
    (fun m _ => pow_nonneg (tau_pos m) _) (mem_Icc.mpr ⟨hn,le_rfl⟩)).trans hm
  have hx : (1 + log n)^((2^(k*4):ℕ)-1) ≤ log n ^ r := by
    unfold r PrimeOutliers.power
    rw [pow_mul (log n) 2]
    exact pow_le_pow_left₀ (by linarith) (by nlinarith) _
  have hy := hu.trans (mul_le_mul_of_nonneg_left (hx.trans hr) hp.le)
  rw [pow_mul,show (4:ℕ) = 2*2 by decide,pow_mul,← sq (n:ℝ)] at hy
  exact Real.le_sqrt_of_sq_le (le_of_sq_le_sq hy hp.le)

theorem factor {n : ℕ} (hn : 0 < n) : P n ≤ tau n := by
  refine le_trans ?_ (WindowIncidence.divisors hn)
  have h : ∏ _p ∈ n.primeFactors, (2:ℝ) = 2 ^ n.primeFactors.card := by simp
  rw [← h]
  refine prod_le_prod₀ (fun p hp => zero_le_one.trans (factor_ge (Nat.prime_of_mem_primeFactors hp)))
    (fun p hp => ?_)
  have h₂ : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  rw [EulerBounds.factor,div_le_iff₀ (by linarith)]
  linarith

def weight (k d : ℕ) : ℝ := tau d ^ k / ((d^2).totient:ℝ)

theorem nonneg (k d : ℕ) : 0 ≤ weight k d :=
  div_nonneg (pow_nonneg (tau_pos _) _) (Nat.cast_nonneg _)

theorem bound {d : ℕ} (hd : 0 < d) (k : ℕ) : weight k d ≤ tau d ^ (k+2) / (d:ℝ)^2 := by
  have h : P (d^2) ≤ tau d ^ 2 :=
    (factor (by positivity)).trans (by rw [sq, sq]; exact submult d d)
  rw [weight,div_eq_mul_inv,← ClassParameters.totient (show 1 ≤ d^2 by
    exact one_le_pow₀ hd),Nat.cast_pow,pow_add,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h (sq_nonneg _))
    (pow_nonneg (tau_pos _) _)

theorem series (k : ℕ) : Summable (weight k) := by
  refine Summable.of_norm_bounded_eventually
    (Real.summable_nat_rpow_inv.mpr (show (1:ℝ) < 3/2 by norm_num)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [tiny (k+2),eventually_ge_atTop 1] with d h hd
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [Real.norm_eq_abs,abs_of_nonneg (nonneg _ _)]
  refine (bound hd k).trans ((div_le_div_of_nonneg_right h (sq_nonneg _)).trans_eq ?_)
  rw [Real.sqrt_eq_rpow,div_eq_iff (by positivity),inv_mul_eq_div,eq_div_iff (by positivity),
    ← Real.rpow_add hp]
  norm_num

theorem uniform (k : ℕ) : ∃ M : ℝ, 0 < M ∧ ∀ I : Finset ℕ, ∑ d ∈ I, weight k d ≤ M := by
  refine ⟨1 + ∑' d, weight k d,add_pos_of_pos_of_nonneg zero_lt_one
    (tsum_nonneg (nonneg k)),fun I => ?_⟩
  exact ((series k).sum_le_tsum I (fun d _ => nonneg _ _)).trans
    (le_add_of_nonneg_left zero_le_one)

end
end SquarePrice
