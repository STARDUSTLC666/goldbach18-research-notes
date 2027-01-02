import GoldbachGemLevel

/-!
# One nonprincipal test on every principal table outside the few-pair set
-/

namespace GemDetector
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open GemCut GemRange FanScale FanFactor BeaconBound BeaconWitness BeaconLevels

variable {b C : ℝ}

def scarce (b : ℝ) (n : ℕ) : Prop :=
  Even n ∧ ((representations n).card:ℝ) < b*n/(log n)^2

def hidden (b C : ℝ) (n : ℕ) : Prop := misses C (level b C n) n

theorem detect (hb : 0 < b) (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N →
      BeaconWitness.factor C * BeaconBound.ratio N * J N <
        level b C N * ((representations N).card:ℝ) →
      flagged C (level b C N) N := by
  filter_upwards [GemLevel.levels hb hc,GemLevel.high hb hc,GemRange.overhead hb hc,
    BeaconBound.bound hc,ProfileSquares.asymptotics] with N hu ht hr hbound hn
  intro he hlarge
  let a := level b C N
  refine ⟨ht,?_⟩
  intro D A hs hp
  obtain ⟨hx,hx',hw,hq,hq',hh⟩ := hu
  refine BeaconWitness.find hp ht hq hq' ?_
  intro hf
  have hl := zero_lt_one.trans_le hx.2.1
  have hn' := hn.1
  have he' := zero_le_one.trans (UniformPairs.factor_one N)
  have hv : 0 ≤ cost C * BeaconBound.ratio N * J N :=
    mul_nonneg (mul_nonneg (BeaconBound.basic hc).le he') (FanScale.positive hn' hn.2.1).le
  have h := hbound he _ hx hx' D A hs hp _ (by unfold threshold;positivity) hf
  have hm : (a:ℝ) * (cost C * BeaconBound.ratio N * J N * log (log N) / log (BeaconLevels.limit a N)) ≤
      2 * (cost C * BeaconBound.ratio N * J N) := by
    rw [← mul_div_assoc,div_le_iff₀ hl]
    linarith only [mul_le_mul_of_nonneg_left hw hv]
  have ha' : 0 ≤ (a:ℝ) := Nat.cast_nonneg _
  unfold BeaconWitness.factor at hlarge
  linarith only [hlarge,hm,hr,mul_le_mul_of_nonneg_left h ha',mul_le_mul_of_nonneg_left hh ha']


theorem necessary (hb : 0 < b) (hc : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, hidden b C n → scarce b n := by
  filter_upwards [detect hb hc,ProfileSquares.asymptotics] with n h hn
  rintro ⟨he,hm⟩
  refine ⟨he,?_⟩
  by_contra! hu
  refine hm (h he ?_)
  have hp := FanScale.positive hn.1 hn.2.1
  have hr : 0 < BeaconBound.ratio n := zero_lt_one.trans_le (UniformPairs.factor_one n)
  have hh : (BeaconWitness.factor C + 1) * BeaconBound.ratio n ≤ level b C n * b := by
    have ht := Nat.le_ceil (multiplier b C * BeaconBound.ratio n)
    have hu : (BeaconWitness.factor C + 1) * BeaconBound.ratio n / b ≤ (level b C n:ℝ) := by
      rw [← div_mul_eq_mul_div]
      exact ht
    exact (div_le_iff₀ hb).mp hu
  have hl : b * J n ≤ (representations n).card := by rwa [J,← mul_div_assoc]
  linarith only [mul_pos hr hp,mul_le_mul_of_nonneg_right hh hp.le,
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (level b C n))]

theorem include_all (b C : ℝ) (n : ℕ) :
    PairFrequency.admissible C n → hidden b C n := contain

end
end GemDetector
