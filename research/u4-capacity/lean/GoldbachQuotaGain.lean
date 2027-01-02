import GoldbachQuotaPrime

/-!
# Estimate the triangular saving at the doubled cutoff
-/

namespace QuotaGain
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanScale FanLoad FanRows FanPrime FanGlobal PrimeWindow QuotaTriangle QuotaWindow QuotaStrip QuotaPrime

def slope (b : ℝ) := 2/b-2*(b-1)
def bonus (b : ℝ) := (max 0 (slope b))^2/2
def saving (b : ℝ) := bonus b + coeff b - expense b

theorem square (N : ℕ) : QuotaPrime.unit N ^ 2 = J N := by
  rw [QuotaPrime.unit,div_pow,sq_sqrt (Nat.cast_nonneg _),J]

theorem lower {b C : ℝ} (hc : 0 ≤ C) (hb : slack b) :
    ∀ᶠ N : ℕ in atTop, slope b * QuotaPrime.unit N ≤ ((tailSet C N).card:ℝ) - 1 := by
  have hh : 0 < b-1 := by linarith only [hb.1]
  filter_upwards [counts hc hb,ProfileSquares.asymptotics,widening hc,RareCut.slow 1 (1/(b-1)),
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop (4*b^2/(b-1)))] with N h hn hw hs hl
  have he := zero_lt_one.trans_le hn.2.1
  have hr : 0 < sqrt N := sqrt_pos.mpr (Nat.cast_pos.mpr hn.1)
  have hz : log N ≤ (log N)^(C+1) := by
    rw [rpow_add_one he.ne']
    exact le_mul_of_one_le_left he.le (one_le_rpow hn.2.1 hc)
  have h₁ : 1 ≤ (b-1)*QuotaPrime.unit N := by
    rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ hh] at hs
    rw [QuotaPrime.unit,← mul_div_assoc,le_div_iff₀ he]
    linarith only [hs]
  have h₂ : 4*b^2*(cutoff C N/log N) ≤ (b-1)*QuotaPrime.unit N := by
    have hu := (div_le_iff₀ hh).mp (hl.trans hz)
    unfold QuotaPrime.unit cutoff
    rw [(basic hn.2.1).1]
    have hx := he.trans_le hz
    field_simp
    linarith only [hu]
  have hd : ((tailSet C N).card:ℝ) + (primes (2*cutoff C N)).card = (primes (sqrt N)).card := by
    unfold tailSet band
    exact_mod_cast card_sdiff_add_card_eq_card (QuotaWindow.nested hw)
  unfold slope
  linarith only [h₁,h₂,hd,h.2.1,h.2.2]

theorem gain {b C : ℝ} (hc : 0 ≤ C) (hb : slack b) :
    ∀ᶠ N : ℕ in atTop, bonus b * J N ≤ triangle (tailSet C N) := by
  filter_upwards [QuotaGain.lower hc hb] with N h
  unfold bonus
  rcases le_total (slope b) 0 with h'|h'
  · rw [max_eq_left h',sq,zero_mul,zero_div,zero_mul]
    exact sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hu : 0 ≤ QuotaPrime.unit N := by
    unfold QuotaPrime.unit
    exact div_nonneg (sqrt_nonneg _) (log_natCast_nonneg _)
  rw [max_eq_right h',← square N,exact_count,div_mul_eq_mul_div,← mul_pow,sq (slope b * QuotaPrime.unit N)]
  exact div_le_div_of_nonneg_right (mul_le_mul (h.trans (sub_le_self _ zero_le_one)) h
    (mul_nonneg h' hu) (Nat.cast_nonneg _)) (by norm_num)

theorem improve {b C : ℝ} (hc : 0 ≤ C) (hb : slack b) :
    ∀ᶠ N : ℕ in atTop, revised C N + saving b * J N ≤ old C N := by
  filter_upwards [gain hc hb,QuotaPrime.charge hc hb,strip hc hb,ready (C+1),widening hc]
    with N hg hp ht hr hw
  have he := QuotaWindow.split (C:=C) hr.1 hw
  unfold saving
  linarith only [hg,hp,ht,he]

end
end QuotaGain
