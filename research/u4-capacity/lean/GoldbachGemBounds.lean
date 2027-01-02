import GoldbachGemResult

/-!
# Subpower moduli and discrepancies exceeding every fixed power below one
-/

namespace GemBounds
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open GemInput GemCut GemRange GemDetector GemResult GemTransfer FanFactor BeaconLevels SignalLift

variable {b C ε : ℝ}

def witness (ε : ℝ) (n : ℕ) (D A : Finset ℕ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ Squarefree q ∧ n.Coprime q ∧ (q:ℝ) ≤ (n:ℝ)^ε ∧
    (q:ℝ) ≤ sqrt n ∧
    (n:ℝ)^(1-ε) < |((fiber q (n % q) D).card:ℝ) - (fiber q (n % q) A).card| ∧
    ∃ χ : DirichletCharacter ℂ q, χ ≠ 1 ∧ (n:ℝ)^(1-ε) < ‖test χ A - test χ D‖

theorem scale (hb : 0 < b) (hc : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (log n)^(level b C n*32) ≤ (n:ℝ)^ε ∧
      (n:ℝ)^(1-ε) ≤ threshold (level b C n) n := by
  filter_upwards [small hb hc (36/ε) (by positivity),limits hb hc,ProfileSquares.asymptotics]
    with n h ha hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn.1
  have hl := zero_lt_one.trans_le hn.2.1
  have hv : (1:ℝ) ≤ level b C n := by exact_mod_cast ha.1
  have hu : (log n)^(level b C n*32+4) ≤ (n:ℝ)^ε := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_rpow hp]
    push_cast
    rw [div_mul_eq_mul_div,div_le_iff₀ hε] at h
    linarith only [h,mul_le_mul_of_nonneg_right hv (zero_le_one.trans hn.2.2.1)]
  refine ⟨(pow_le_pow_right₀ hn.2.1 (Nat.le_add_right _ 4)).trans hu,?_⟩
  rw [Real.rpow_sub hp,Real.rpow_one,threshold]
  exact div_le_div_of_nonneg_left hp.le (by positivity) hu

theorem pointwise (hb : 0 < b) (hc : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ¬hidden b C n →
      ∀ D A, Shape n D A → Principal C n D A → witness ε n D A := by
  filter_upwards [scale hb hc hε] with n h
  intro he hv D A hs hp
  have hf : flagged C (level b C n) n := by
    by_contra hn
    exact hv ⟨he,hn⟩
  obtain ⟨q,hq,hf,hu,hh,hr,hd,χ,ht,hχ⟩ := hf.2 D A hs hp
  exact ⟨q,hq,hf,hu,hh.trans h.1,hr,h.2.trans_lt hd,χ,ht,h.2.trans_lt hχ⟩

theorem towards_one (h : SumEndpoint (29/225)) :
    ∃ b D : ℝ, 0 < b ∧ 0 < D ∧ ∀ C : ℝ, 0 ≤ C →
      (∀ᶠ X : ℕ in atTop, (((Icc X (2*X)).filter (hidden b C)).card:ℝ) ≤
        (X:ℝ)^(29/225:ℝ) * (logScale X)^D) ∧
      (∀ n, PairFrequency.admissible C n → hidden b C n) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Even n → ¬hidden b C n →
        ∀ P A, Shape n P A → Principal C n P A → witness ε n P A := by
  obtain ⟨b,_,D,hb,_,hd,hf⟩ := GemResult.endpoint h
  refine ⟨b,D,hb,hd,fun C hc => ⟨?_,include_all b C,fun _ hε => pointwise hb hc hε⟩⟩
  filter_upwards [hf C hc] with X hx
  rw [← GemTransfer.cardinal]
  exact hx.1.1

end
end GemBounds
