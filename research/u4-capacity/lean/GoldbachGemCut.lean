import GoldbachAnchorBalance

/-!
# One normalized exceptional set and one test range for each exponent
-/

namespace GemCut
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanScale FanFactor BeaconWitness BeaconLevels

def thin (n : ℕ) : Prop := Even n ∧
    (representations n).card * (log n)^2 ≤ BeaconBound.ratio n * n / 128

def flagged (C : ℝ) (a n : ℕ) : Prop :=
  tolerance C n < threshold a n ∧
    ∀ D A, Shape n D A → Principal C n D A → detectable a n D A

def misses (C : ℝ) (a n : ℕ) : Prop := Even n ∧ ¬flagged C a n

theorem excludes {C : ℝ} {a n : ℕ} (h : flagged C a n) :
    ¬PairFrequency.admissible C n := by
  rintro ⟨_,D,A,hs,ht⟩
  obtain ⟨q,hq,_,_,_,hu,_,χ,_,hx⟩ := h.2 D A hs (BeaconNormal.principal_only ht)
  have : NeZero q := ⟨hq.ne'⟩
  exact hx.not_ge ((ht q χ hu).trans h.1.le)

theorem contain {C : ℝ} {a n : ℕ} (h : PairFrequency.admissible C n) :
    misses C a n := ⟨h.1,fun hf => excludes hf h⟩

theorem fixed {C : ℝ} (hc : 0 ≤ C) :
    ∃ a : ℕ, 1 ≤ a ∧ ∀ᶠ n : ℕ in atTop, misses C a n → thin n := by
  obtain ⟨a,ha⟩ := exists_nat_gt (max 1 (128 * BeaconWitness.factor C))
  have ha' : 1 ≤ a := by exact_mod_cast (le_max_left _ _).trans ha.le
  refine ⟨a,ha',?_⟩
  filter_upwards [detect hc ha',ProfileSquares.asymptotics] with n hd hn
  rintro ⟨he,hm⟩
  refine ⟨he,?_⟩
  by_contra! h
  refine hm (hd he ?_)
  have hp : 0 < (a : ℝ) := Nat.cast_pos.mpr ha'
  have hr : 0 ≤ BeaconBound.ratio n := zero_le_one.trans (UniformPairs.factor_one n)
  have hu := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans ha.le)
    (mul_nonneg hr (Nat.cast_nonneg (α:=ℝ) n))
  rw [J,← mul_div_assoc,div_lt_iff₀ (pow_pos (zero_lt_one.trans_le hn.2.1) 2)]
  linarith only [hu,mul_lt_mul_of_pos_left h hp]

theorem common {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, PairFrequency.admissible C n → thin n := by
  obtain ⟨a,_,ha⟩ := fixed hc
  filter_upwards [ha] with n h
  exact fun ht => h (contain (a:=a) ht)

end
end GemCut
