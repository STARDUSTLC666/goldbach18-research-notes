import GoldbachTraceTrim

/-!
# Testing only pairs of high conductor is still equivalent to a lower bound for prime pairs
-/

namespace TraceRobust
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ArithmeticFunction.vonMangoldt ComplexConjugate
noncomputable section

open TraceTrim TraceGaps TraceCriterion TraceCompare TraceTail TraceTwist TraceScale

def deficit {N : ℕ} [NeZero N] (η : DirichletCharacter ℂ N)
    (E : Finset (DirichletCharacter ℂ N)) :=
  (TraceMangoldt.main N)^2 - pairedSum η E

theorem control : ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), bounded N →
    ∀ η : DirichletCharacter ℂ N, η.Odd → ∀ E, allowed E →
    |deficit η E - TraceCompare.gap N| ≤ 5 * weight N := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [stable,hg.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp hg).eventually (eventually_ge_atTop 1)] with N h hl he
  intro hz hb η ho E hE
  rw [deficit,TraceCompare.gap,sub_sub_sub_cancel_left,weight,← mul_assoc]
  exact (h hz hb η ho E hE).trans (mul_le_mul_of_nonneg_left
    (TraceScale.lower (N:=N) hl he).1 (by positivity))

theorem transfer_pair : ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), bounded N →
    ∀ η : DirichletCharacter ℂ N, η.Odd → ∀ E, allowed E → ∀ B : ℝ,
    (((representations N).card:ℝ) ≤ B * scale N → deficit η E ≤ (B+7) * weight N) ∧
    (deficit η E ≤ B * weight N → ((representations N).card:ℝ) ≤ (4*B+25) * scale N) := by
  filter_upwards [control,TraceCompare.transfer] with N h ht
  intro hz hb η ho E hE B
  have hr : regular N := fun χ hχ => hb χ (mem_filter.mp hχ).1
  obtain ⟨hl,hu⟩ := abs_le.mp (h hz hb η ho E hE)
  constructor
  · intro hh
    linarith only [hu,(ht hz hr B).1 hh]
  intro hh
  have hv := (ht hz hr (B+5)).2 (by linarith only [hl,hh])
  linarith only [hv]

def oneTwist : Prop := ∀ B : ℝ, ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N →
  ∃ η : DirichletCharacter ℂ N, η.Odd ∧ ∃ E, allowed E ∧ B * weight N < deficit η E

theorem exact_odd (hb : ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → bounded N) :
    oneTwist ↔ frequentPairs := by
  constructor
  · intro h B
    filter_upwards [h (B+7),hb,transfer_pair,eventually_gt_atTop 0] with N ht hn hu hp
    intro he
    have hz : NeZero N := ⟨hp.ne'⟩
    obtain ⟨η,ho,E,hE,hw⟩ := ht hz he
    exact lt_of_not_ge fun hv => hw.not_ge ((hu hz (hn hz he) η ho E hE B).1 hv)
  intro h B
  filter_upwards [h (4*B+25),hb,transfer_pair,eventually_gt_atTop 2] with N ht hn hu hp
  intro hz he
  obtain ⟨η,ho⟩ := odd_exists hp
  have hE : allowed (N:=N) ∅ := by simp [allowed]
  exact ⟨η,ho,∅,hE,lt_of_not_ge fun hv =>
    (ht he).not_ge ((hu hz (hn hz he) η ho ∅ hE B).2 hv)⟩

theorem exact_of_estimate {K : ℝ} (hk : 0 < K) (h : PsiBlock.Estimate K) :
    oneTwist ↔ frequentPairs := by
  apply exact_odd
  filter_upwards [all_of_psi hk h] with N hn
  exact fun hz _ => hn hz

theorem sufficient {K : ℝ} (hk : 0 < K) (h : PsiBlock.Estimate K) (ht : oneTwist) :
    Published :=
  PrimeInverse.sufficient ((exact_of_estimate hk h).mp ht)

end
end TraceRobust
