import GoldbachGemCut

/-!
# A subpower modulus range adaptive to the local Euler product
-/

namespace GemRange
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanScale BeaconLevels BeaconBound ExplicitCertificates

def multiplier (b C : ℝ) := (BeaconWitness.factor C + 1) / b
def level (b C : ℝ) (n : ℕ) := ⌈multiplier b C * BeaconBound.ratio n⌉₊
def size (b C : ℝ) := 36 * multiplier b C + 1

variable {b C : ℝ}

theorem positive (hb : 0 < b) (hc : 0 ≤ C) : 0 < multiplier b C := by
  have := BeaconBound.basic hc
  unfold multiplier BeaconWitness.factor
  positivity

theorem limits (hb : 0 < b) (hc : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ level b C n ∧ (level b C n:ℝ) ≤ size b C * log (log n) := by
  filter_upwards [FactorLoss.upper,ProfileSquares.asymptotics] with n h hn
  have hr : 0 < BeaconBound.ratio n := zero_lt_one.trans_le (UniformPairs.factor_one n)
  have hm := positive hb hc
  have hp := mul_pos hm hr
  have hh : BeaconBound.ratio n ≤ 36 * log (log n) := h
  refine ⟨Nat.ceil_pos.mpr hp, (Nat.ceil_lt_add_one hp.le).le.trans ?_⟩
  unfold size
  linarith only [hn.2.2.1,mul_le_mul_of_nonneg_left hh hm.le]

theorem small (hb : 0 < b) (hc : 0 ≤ C) (K : ℝ) (hk : 0 < K) :
    ∀ᶠ n : ℕ in atTop, K * ((level b C n : ℝ) * log (log n)) ≤ log n := by
  filter_upwards [limits hb hc,TwistLevels.logpower 2 (K * size b C),ProfileSquares.asymptotics]
    with n h hs hn
  change K * size b C * log (log n)^2 ≤ log n at hs
  have hv := mul_le_mul_of_nonneg_right h.2 (zero_le_one.trans hn.2.2.1)
  linarith only [hs,mul_le_mul_of_nonneg_left hv hk.le]

theorem overhead (hb : 0 < b) (hc : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, 22*(level b C n:ℝ)*err n ≤ BeaconBound.ratio n * J n := by
  filter_upwards [small hb hc 22 (by norm_num),ProfileSquares.asymptotics] with n h hn
  have hl := zero_lt_one.trans_le hn.2.1
  have hp := hn.1
  refine le_trans ?_ (le_mul_of_one_le_left (FanScale.positive hp hn.2.1).le
    (UniformPairs.factor_one n))
  rw [err,J]
  field_simp
  refine le_trans ?_ (le_self_pow₀ hn.2.1 (by decide : (2:ℕ) ≠ 0))
  linarith only [h,mul_le_mul_of_nonneg_left hn.2.2.1 (Nat.cast_nonneg (α:=ℝ) (level b C n))]

end
end GemRange
