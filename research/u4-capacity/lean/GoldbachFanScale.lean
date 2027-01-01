import GoldbachFanMertens

/-!
# Cut at the square root divided by a real power of log N
-/

namespace FanScale
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanPrime

def low (a : ℝ) (N : ℕ) := lower (a-4) N
def high (a : ℝ) (N : ℕ) := upper (a-4) N
def window (a : ℝ) (N : ℕ) := band (low a N) (sqrt N)
def J (N : ℕ) := (N:ℝ) / log N ^ 2
def V (N : ℕ) := log (log N) * J N

theorem basic {a : ℝ} {N : ℕ} (hl : 1 ≤ log N) :
    low a N = sqrt N / (log N)^a ∧ high a N = sqrt N * (log N)^a := by
  have hp := zero_lt_one.trans_le hl
  have hs : smoothScale (a-4) N = (log N)^a := by
    rw [smoothScale,← rpow_add_natCast hp.ne']
    norm_num
  unfold low high lower upper
  rw [hs]
  exact ⟨rfl,rfl⟩

theorem cut {a : ℝ} (ha : 0 ≤ a) {N : ℕ} (hl : 1 ≤ log N) :
    low a N ≤ sqrt N ∧ sqrt N ≤ high a N := by
  rw [(basic hl).1,(basic hl).2]
  have h := one_le_rpow hl ha
  exact ⟨div_le_self (sqrt_nonneg _) h,le_mul_of_one_le_right (sqrt_nonneg _) h⟩

theorem log_low (a : ℝ) {N : ℕ} (hN : 1 < (N:ℝ)) :
    log (low a N) = log N / 2 - a*log (log N) := by
  rw [low,CapacityUpper.log_lower hN]
  ring

theorem grows (a : ℝ) : Tendsto (low a) atTop atTop := CapacityUpper.lower_grows _

theorem root : Tendsto (fun N : ℕ => sqrt N) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem logs : Tendsto (fun N : ℕ => log (log N)) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))

theorem positive {N : ℕ} (hn : 0 < N) (hl : 1 ≤ log N) : 0 < J N := by
  unfold J; positivity

theorem ratio (a : ℝ) {b : ℝ} (hb : slack b) :
    ∀ᶠ N : ℕ in atTop, log N ≤ 2*b*log (low a N) := by
  have hp : 0 < b-1 := sub_pos.mpr hb.1
  filter_upwards [TwistLevels.logpower 1 (2*b*a/(b-1)),eventually_gt_atTop 1] with N h hn
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ hp] at h
  rw [log_low _ (by exact_mod_cast hn)]
  change 2*b*a * log (log N) ≤ log N * (b-1) at h
  linarith

theorem main_weight {a b : ℝ} (ha : 0 ≤ a) (hb : slack b) :
    ∀ᶠ N : ℕ in atTop, 1/b * (a*log (log N))-4 ≤ weight (low a N) (sqrt N) ∧
      weight (low a N) (sqrt N) ≤ b*(a*log (log N))+4 := by
  filter_upwards [(grows a).eventually (FanMertens.bounds hb),ProfileSquares.asymptotics,
    eventually_gt_atTop 1] with N h hl hn
  have he := h _ (cut ha hl.2.1).1
  rw [log_sqrt (Nat.cast_nonneg _),log_low _ (by exact_mod_cast hn),sub_sub_cancel] at he
  exact he

theorem absorb {u v : ℝ} (h : u < v) (M : ℝ) :
    ∀ᶠ N : ℕ in atTop, u * V N + M * J N ≤ v * V N := by
  filter_upwards [logs.eventually (eventually_ge_atTop (M/(v-u)))] with N hn
  have ht := (div_le_iff₀ (sub_pos.mpr h)).mp hn
  have hh : 0 ≤ J N := div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  unfold V
  linarith only [mul_le_mul_of_nonneg_right ht hh]

end
end FanScale
