import GoldbachBalanceRemaining

/-!
# Vanishing exceptional proportion at tolerance three over log N
-/

namespace BalanceFrequency
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open DeficitMean DeficitBudget BalanceTail BalanceLevels BalancePath PrimeWindow

theorem long : ∀ᶠ N : ℕ in atTop, (log N)^8 ≤ top N := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht : Tendsto (fun N : ℕ => (log (log N))^2 / log N) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero.comp hg
  filter_upwards [eventually_ready,ht.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ) < 1/9216))] with N h hx
  have hl := zero_lt_one.trans_le h.hl
  have hh := zero_lt_one.trans_le h.hll
  have h₁ := (div_lt_iff₀ hl).mp hx
  have h₂ : (log N)^9 ≤ exp (ceiling N) := by
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow,ceiling,le_div_iff₀ (by positivity)]
    push_cast
    linarith only [h₁]
  have h₃ : 2 ≤ log N := by linarith only [h.hL,h.hll]
  have h₄ := Nat.lt_floor_add_one (exp (ceiling N))
  change exp (ceiling N) < (top N:ℝ) + 1 at h₄
  linarith only [h₂,h₄,one_le_pow₀ (n:=8) h.hl,
    mul_le_mul_of_nonneg_right h₃ (pow_nonneg hl.le 8)]

theorem cardinal {N : ℕ} {F : Finset ℕ} (h : Ready N)
    (hf : F.card * (1/log N)^2 ≤ 2 * allowance N (1/log N)) :
    (F.card:ℝ) ≤ 256 * (log N)^5 := by
  have hl := zero_lt_one.trans_le h.hl
  have hh := zero_lt_one.trans_le h.hll
  have hx : log (log N / log (log N)) ≤ log N :=
    (Real.log_le_log (div_pos hl hh) (div_le_self hl.le h.hll)).trans
      (by linarith only [h.hL,h.hll])
  have hy : 3 * log (log N) / (1/log N) + 1 ≤ 4 * (log N)^2 := by
    rw [div_div_eq_mul_div,div_one]
    linarith only [one_le_pow₀ (n:=2) h.hl,mul_le_mul_of_nonneg_right
      (show log (log N) ≤ log N by linarith only [h.hL,h.hll]) hl.le]
  have h₁ : allowance N (1/log N) ≤ 4 * (log N)^2 * (2 * (16 * log N)) := by
    unfold allowance threshold
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ 2 * (16 * log N)))
    exact mul_le_mul_of_nonneg_left (by linarith only [hx]) (by positivity)
  rw [one_div] at h₁
  rw [one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hf
  linarith only [hf,mul_le_mul_of_nonneg_right h₁ (pow_nonneg hl.le 2)]

theorem fraction {N z : ℕ} {F : Finset ℕ} (h : Ready N) (hz : z ≤ top N)
    (hx : (log N)^8 ≤ z) (ht : (z:ℝ)/2 ≤ theta z)
    (hf : (F.card:ℝ) ≤ 256 * (log N)^5) :
    F.card * log N < (z.primesLE.card:ℝ) := by
  have hl := zero_lt_one.trans_le h.hl
  have hh := zero_lt_one.trans_le h.hll
  have hp : 0 < (z:ℝ) := (pow_pos hl 8).trans_le hx
  have h₁ : log z ≤ log N := by
    refine le_trans ((log_le_iff_le_exp hp).mpr
      ((Nat.cast_le.mpr hz).trans (Nat.floor_le (exp_pos (ceiling N)).le))) ?_
    exact div_le_self hl.le (by linarith only [h.hll])
  have h₂ := (DeficitMean.primes ht).trans
    (mul_le_mul_of_nonneg_left h₁ (by positivity))
  apply lt_of_mul_lt_mul_right _ hl.le
  have h₃ : 512 < log N := by linarith only [h.hL,h.hll]
  linarith only [mul_lt_mul_of_pos_right h₃ (pow_pos hl 7),
    mul_le_mul_of_nonneg_right hf (pow_nonneg hl.le 2),hx,h₂]

end
end BalanceFrequency
