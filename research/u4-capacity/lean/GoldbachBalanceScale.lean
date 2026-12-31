import GoldbachBalanceOriginal

/-!
# Geometric size bins for an arbitrary decreasing sequence of large sets
-/

namespace BalanceScale
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open PairedAsymptotic BalanceLevels

def key (N : ℕ) (δ : ℝ) (U : Finset ℕ) := ⌊log (U.card / scale N) / δ⌋₊
def bins (N : ℕ) (δ : ℝ) := range (⌊3 * log (log N) / δ⌋₊ + 1)

theorem positive {N : ℕ} (h : Ready N) : 0 < scale N := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr h.hn
  have hl := zero_lt_one.trans_le h.hl
  have hll := zero_lt_one.trans_le h.hll
  unfold scale
  positivity

theorem size {N : ℕ} {δ : ℝ} (h : Ready N) (hd : 0 < δ) :
    ((bins N δ).card:ℝ) ≤ 3 * log (log N) / δ + 1 := by
  have hll := zero_lt_one.trans_le h.hll
  rw [bins,card_range,Nat.cast_add,Nat.cast_one]
  exact add_le_add (Nat.floor_le (by positivity)) le_rfl

theorem inside {N : ℕ} {δ : ℝ} (h : Ready N) (hd : 0 < δ) {U : Finset ℕ}
    (hu : scale N < U.card) (hu' : U.card ≤ N) : key N δ U ∈ bins N δ := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr h.hn
  have hl := zero_lt_one.trans_le h.hl
  have hll := zero_lt_one.trans_le h.hll
  have h₁ : U.card / scale N ≤ (log N)^3 := by
    rw [div_le_iff₀ (positive h),scale,← mul_div_assoc]
    have he : (log N)^3 * ((N:ℝ) * (log (log N))^2) / (log N)^3 =
        N * (log (log N))^2 := by field_simp
    rw [he]
    exact (Nat.cast_le.mpr hu').trans (le_mul_of_one_le_right hp.le (one_le_pow₀ h.hll))
  have h₂ := Real.log_le_log (div_pos ((positive h).trans hu) (positive h)) h₁
  rw [Real.log_pow] at h₂
  push_cast at h₂
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
    (div_le_div_of_nonneg_right h₂ hd.le)))

theorem close {N : ℕ} {δ : ℝ} {U T : Finset ℕ} (h : Ready N) (hd : 0 < δ)
    (ht : scale N < T.card) (hu : scale N < U.card) (he : key N δ T = key N δ U) :
    (U.card:ℝ) - T.card ≤ U.card * δ := by
  have hs := positive h
  have hx := hs.trans ht
  have hy := hs.trans hu
  have h₁ : (key N δ T:ℝ) ≤ log (T.card / scale N) / δ :=
    Nat.floor_le (div_nonneg (Real.log_nonneg ((le_div_iff₀ hs).mpr (by simpa using ht.le))) hd.le)
  have h₂ : log (U.card / scale N) / δ < (key N δ U:ℝ) + 1 := Nat.lt_floor_add_one _
  rw [← he] at h₂
  have h₃ := (div_lt_iff₀ hd).mp h₂
  have h₄ := (le_div_iff₀ hd).mp h₁
  rw [Real.log_div hy.ne' hs.ne'] at h₃
  rw [Real.log_div hx.ne' hs.ne'] at h₄
  have h₅ := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne',inv_div] at h₅
  have h₆ : 1 - (T.card:ℝ)/U.card ≤ δ := by linarith only [h₃,h₄,h₅]
  rw [sub_le_comm,le_div_iff₀' hy] at h₆
  linarith only [h₆]

end
end BalanceScale
