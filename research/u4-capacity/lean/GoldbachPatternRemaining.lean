import GoldbachPatternMix

/-!
# Exact reduction adding the joint restrictions to the previous conditions

All tests and the choice of the marked prime set refer to the original
swap. Neither a subset nor a restored set has to pass new character tests.
-/

namespace PatternRemaining
open Filter Finset Real PatternTransfer PatternLaw PatternAtoms ClassCapacity CleanRows
  ProfileDivisors ProfileTransfer SwapAveraging CharacterTransfer PairedAsymptotic MaskCapacity PatternEvent PatternScore
  TauReduction PrimeCount OneSmall SemiprimeReduction
open scoped Classical
noncomputable section

def diffuse (N : ℕ) (V : Finset ℕ) : Prop :=
  ∀ U ⊆ V, V.card ≤ 2*U.card →
    (∀ q : ℕ, 1 ≤ q → q ≤ level N → ∀ W : Finset ℕ, legal N q W →
      PatternKL.divergence N q W U < ell N - log (ell N)) ∧ ¬ PatternMix.covered N U

theorem alternative {C : ℝ} (hc : 0 ≤ C) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ V ⊆ D ∪ A, (V.card:ℝ) ≤ M * scale N ∨ diffuse N V := by
  obtain ⟨K,hK,h⟩ := PatternKL.sharp hc
  let Q := max K (128 * coeff C + 534)
  have hp : 0 < Q := hK.trans_le (le_max_left _ _)
  refine ⟨2*Q,by positivity,?_⟩
  filter_upwards [h,PatternMix.sharp hc] with N h₁ h₂
  intro he D A hs ht V hv
  refine or_iff_not_imp_left.mpr fun hlarge U hu hsize => ?_
  have hF := MarkedUniform.scale_nonneg N
  have hU : Q * scale N < (U.card:ℝ) := by
    have hsize' : (V.card:ℝ) ≤ 2*(U.card:ℝ) := by exact_mod_cast hsize
    linarith only [not_le.mp hlarge,hsize']
  constructor
  · intro q hq hQ W hw
    by_contra! hfail
    exact hU.not_ge ((h₁ he D A hs ht U (hu.trans hv) q hq hQ W hw hfail).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hF))
  intro hf
  exact hU.not_ge ((h₂ he D A hs ht U (hu.trans hv) hf).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hF))

def Claim (H : ℝ) (k : ℕ) : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ K M : ℝ, 1 ≤ K ∧ 0 < M ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∃ B ⊆ allSmall N, MarkedKernel.cost B ≤ K ∧
        (RemainingCapacity.spread H N (residual C K k N B D A) →
          diffuse N (residual C K k N B D A) →
          ((residual C K k N B D A).card:ℝ) ≤ M * scale N)

theorem exact_remaining {H : ℝ} (hh : 0 ≤ H) {k : ℕ} (hk : 1 ≤ k) :
    Published ↔ Claim H k := by
  rw [RemainingCapacity.exact_remaining hh hk]
  constructor
  · intro h C hc
    obtain ⟨K,M,hK,hM,hu⟩ := h C hc
    refine ⟨K,M,hK,hM,?_⟩
    filter_upwards [hu] with N hn
    intro he D A hs ht
    obtain ⟨B,hB,hc',hb⟩ := hn he D A hs ht
    exact ⟨B,hB,hc',fun hs' _ => hb hs'⟩
  intro h C hc
  obtain ⟨K,M,hK,hM,hu⟩ := h C hc
  obtain ⟨Q,hQ,hv⟩ := alternative hc
  refine ⟨K,max M Q,hK,hM.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hu,hv] with N hn hr
  intro he D A hs ht
  obtain ⟨B,hB,hc',hb⟩ := hn he D A hs ht
  have hsub : residual C K k N B D A ⊆ D ∪ A := fun _ hd => mem_union_left _
    (Restorable.free_iff.mp (rest_sub (mem_filter.mp hd).1)).1
  refine ⟨B,hB,hc',fun hs' => ?_⟩
  rcases hr he D A hs ht _ hsub with hq|hq
  · exact hq.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (MarkedUniform.scale_nonneg N))
  exact (hb hs' hq).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (MarkedUniform.scale_nonneg N))

end
end PatternRemaining
