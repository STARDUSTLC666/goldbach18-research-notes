import GoldbachTraceRobust

/-!
# The U4 residual without a conjectural premise, and under the uniform character estimate
-/

namespace TraceRemaining
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ArithmeticFunction.vonMangoldt ComplexConjugate
noncomputable section

open TraceTail TraceGaps TraceTrim TraceRobust TraceCompare TraceObstruction TraceMany

def critical (B : ℝ) (N : ℕ) [NeZero N] : Prop :=
  bounded N ∧ (3:ℝ)/4 * (N:ℝ)^2 < bulk N ∧
    ∀ η : DirichletCharacter ℂ N, η.Odd →
      (N:ℝ) < 4 * ((separated η).card:ℝ) * (log N)^6 ∧
      ∀ E, allowed E → deficit η E ≤ B * weight N

theorem forced {C : ℝ} (hc : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N),
      PairFrequency.admissible C N → bounded N → critical B N := by
  obtain ⟨B,hB,hs⟩ := ExplicitCertificates.representation_estimate hc
  refine ⟨B+7,by positivity,?_⟩
  filter_upwards [hs,transfer_pair,plentiful hc,tension hc (show (0:ℝ)<1/4 by norm_num)]
    with N h ht hp hh
  intro hz ha hb
  have hr : regular N := fun χ hχ => hb χ (mem_filter.mp hχ).1
  refine ⟨hb,by linarith only [hh hz ha hr],?_⟩
  intro η ho
  refine ⟨hp hz ha hb η ho,?_⟩
  intro E hE
  obtain ⟨he,D,A,hd,ha⟩ := ha
  exact (ht hz hb η ho E hE B).1 (h he D A hd ha)

def Residual (extra : ∀ N : ℕ, [NeZero N] → Prop) : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∀ B : ℝ, 0 < B → ∃ M : ℝ, 0 < M ∧
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → critical B N ∨ extra N →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
        ((Restorable.free N D A).card:ℝ) ≤ M * scale N

def exceptional (N : ℕ) [NeZero N] := ¬ bounded N
def noneNeeded (N : ℕ) [NeZero N] : Prop := False

theorem necessary {extra : ∀ N : ℕ, [NeZero N] → Prop} (h : Published) :
    Residual extra := by
  intro C hc _ _
  obtain ⟨M,hM,hh⟩ := ExplicitCertificates.exact_free.mp h C hc
  refine ⟨M,hM,?_⟩
  filter_upwards [hh] with N hn
  exact fun _ he _ => hn he

theorem resolve {extra : ∀ N : ℕ, [NeZero N] → Prop}
    (hh : ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → bounded N ∨ extra N)
    (hr : Residual extra) : Published := by
  apply ExplicitCertificates.exact_free.mpr
  intro C hc
  obtain ⟨B,hB,hf⟩ := forced hc
  obtain ⟨M,hM,hm⟩ := hr C hc B hB
  refine ⟨M,hM,?_⟩
  filter_upwards [hf,hm,hh,eventually_gt_atTop 0] with N h ht hu hn
  intro he D A hs hv
  have hz : NeZero N := ⟨hn.ne'⟩
  apply ht hz he _ D A hs hv
  exact (hu hz he).imp_left (h hz ⟨he,D,A,hs,hv⟩)

theorem exact_remaining : Published ↔ Residual exceptional := by
  refine ⟨necessary,resolve ?_⟩
  exact Eventually.of_forall fun N _ _ => Classical.em (bounded N)

theorem exact_of_psi {K : ℝ} (hk : 0 < K) (h : PsiBlock.Estimate K) :
    Published ↔ Residual noneNeeded := by
  refine ⟨necessary,resolve ?_⟩
  filter_upwards [all_of_psi hk h] with N hn
  exact fun hz _ => Or.inl (hn hz)

end
end TraceRemaining
