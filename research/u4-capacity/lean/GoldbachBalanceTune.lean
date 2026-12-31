import GoldbachBalanceTransfer

/-!
# Choosing the tilt from the observed triangular discrimination
-/

namespace BalanceTune
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open BalanceLevels BalanceSignal DeficitBudget DeficitDensity PrimeFamilies

def discrepancy (N m : ℕ) (U : Finset ℕ) := total (small N m) U
def amount (N : ℕ) (H : ℝ) := min (H/4) (4*log (log N))
def rate (N : ℕ) (H : ℝ) := amount N H / H
def score (N m : ℕ) (U : Finset ℕ) := exp (amount N (discrepancy N m U) / 4)

theorem sub (N m : ℕ) : small N m ⊆ usable N m := filter_subset _ _

theorem primes (N m : ℕ) : good (small N m) :=
  fun p hp => (BalanceSieve.valid N m).1 p (sub N m hp)

theorem positive (N m : ℕ) (U : Finset ℕ) : 0 ≤ discrepancy N m U :=
  BalanceSignal.nonneg (primes N m) U

theorem bounds {N : ℕ} (h : Ready N) (m : ℕ) (U : Finset ℕ) :
    1 ≤ score N m U ∧ score N m U ≤ log N := by
  have hx := positive N m U
  have hy := zero_lt_one.trans_le h.hll
  constructor
  · rw [score,Real.one_le_exp_iff]
    exact div_nonneg (le_min (by positivity) (by positivity)) (by norm_num)
  rw [score,← Real.le_log_iff_exp_le (zero_lt_one.trans_le h.hl)]
  linarith only [show amount N (discrepancy N m U) ≤ 4 * log (log N) from min_le_right _ _]

theorem tune {N : ℕ} {H : ℝ} (h : Ready N) (hx : 0 ≤ H) :
    0 ≤ amount N H ∧ amount N H ≤ depth N ∧
    rate N H * H = amount N H ∧ |rate N H| ≤ 1/2 ∧ |2 * rate N H| ≤ 1/2 ∧
    (rate N H)^2 * H ≤ amount N H / 4 ∧ (2*rate N H)^2 * H ≤ 4 * log (log N) := by
  have hy := zero_lt_one.trans_le h.hll
  have ht : 0 ≤ amount N H := le_min (by positivity) (by positivity)
  have ht' : amount N H ≤ 4 * log (log N) := min_le_right _ _
  have hl : amount N H ≤ H/4 := min_le_left _ _
  have ha : 0 ≤ rate N H := div_nonneg ht hx
  have h₀ : rate N H * H = amount N H ∧ rate N H ≤ 1/4 := by
    rcases hx.eq_or_lt with h₁|h₁
    · have h₂ : amount N H = 0 := by linarith
      simp [rate,h₂]
    exact ⟨div_mul_cancel₀ _ h₁.ne', (div_le_iff₀ h₁).mpr (by linarith only [hl])⟩
  have ht₁ : rate N H ^ 2 * H ≤ amount N H / 4 := by
    rw [sq,mul_assoc,h₀.1]
    linarith only [mul_le_mul_of_nonneg_right h₀.2 ht]
  refine ⟨ht,ht'.trans (degree h).2.2.1,h₀.1,?_,?_,ht₁,?_⟩
  · rw [abs_of_nonneg ha]
    linarith only [h₀.2]
  · rw [abs_of_nonneg (by positivity : 0 ≤ 2*rate N H)]
    linarith only [h₀.2]
  linarith only [ht₁,ht']

end
end BalanceTune
