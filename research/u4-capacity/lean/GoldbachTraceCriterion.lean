import GoldbachTraceCompare

/-!
# What a uniform spectral bound would already imply for prime representations
-/

namespace TraceCriterion
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ArithmeticFunction.vonMangoldt ComplexConjugate
noncomputable section

open TraceCompare TraceTail

def frequentPairs : Prop := ∀ B : ℝ, ∀ᶠ N : ℕ in atTop, Even N →
  B * scale N < ((representations N).card:ℝ)

def separation : Prop := ∀ B : ℝ, ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N →
  B * weight N < TraceCompare.gap N

theorem exact_test (hr : ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → regular N) :
    separation ↔ frequentPairs := by
  constructor
  · intro h B
    filter_upwards [h (B+2),hr,transfer,eventually_gt_atTop 0] with N hn ht hu hp
    intro he
    have hz : NeZero N := ⟨hp.ne'⟩
    exact lt_of_not_ge fun hw => (hn hz he).not_ge ((hu hz (ht hz he) B).1 hw)
  intro h B
  filter_upwards [h (4*B+5),hr,transfer] with N hn ht hu
  intro hz he
  exact lt_of_not_ge fun hw => (hn he).not_ge ((hu hz (ht hz he) B).2 hw)

theorem exact_of_psi {K : ℝ} (hk : 0 < K) (h : PsiBlock.Estimate K) :
    separation ↔ frequentPairs := by
  apply exact_test
  filter_upwards [regular_of_psi hk h] with N hn
  exact fun hz _ => hn hz

theorem sufficient {K : ℝ} (hk : 0 < K) (h : PsiBlock.Estimate K)
    (hs : separation) : Published :=
  PrimeInverse.sufficient ((exact_of_psi hk h).mp hs)

theorem no_swaps {K C : ℝ} (hk : 0 < K) (h : PsiBlock.Estimate K)
    (hs : separation) (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ¬ PairFrequency.admissible C N := by
  obtain ⟨B,_,hb⟩ := ExplicitCertificates.representation_estimate hc
  filter_upwards [hb,(exact_of_psi hk h).mp hs B] with N hn ht
  rintro ⟨he,D,A,hD,hA⟩
  exact (ht he).not_ge (hn he D A hD hA)

end
end TraceCriterion
