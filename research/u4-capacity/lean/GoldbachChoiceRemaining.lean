import GoldbachClassUnion

/-!
# Exact U4 reduction after simultaneous concentration estimates

The new conditions are imposed in addition to the earlier restrictions.
All estimates still use the unmodified swap.
-/

namespace ChoiceRemaining
open Filter Finset Real PrimeFamilies ProfileDivisors DivisorMoments
  PeriodicSieve CharacterTransfer SemiprimeReduction SwapAveraging LocalSieve LocalMobius ProfileTransfer LocalTransfer CommonErrors PatternLaw MaskAverage PatternAtoms ClassCapacity MaskCapacity CommonSet CommonAtoms PairedAsymptotic
  TauReduction PrimeCount OneSmall
open scoped Classical
noncomputable section

def diffuse (N : ℕ) (V : Finset ℕ) : Prop :=
  ∀ U ⊆ V, V.card ≤ 2*U.card →
    (∀ (q : ℕ → ℕ) (W : ℕ → Finset ℕ), LocalChoice.eligible N U q W →
      LocalChoice.gain N U q W < ell N - log (ell N)) ∧
    ¬ CommonCover.covered N U ∧ ¬ ClassUnion.covered N U

theorem alternative {C : ℝ} (hc : 0 ≤ C) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ V ⊆ D ∪ A, (V.card:ℝ) ≤ M * scale N ∨ diffuse N V := by
  obtain ⟨K,hK,h⟩ := LocalChoice.sharp hc
  let Q := max K (factor C + 7)
  have hp : 0 < Q := hK.trans_le (le_max_left _ _)
  refine ⟨2*Q,by positivity,?_⟩
  filter_upwards [h,CommonCover.sharp hc,ClassUnion.sharp hc] with N h₁ h₂ h₃
  intro he D A hs ht V hv
  refine or_iff_not_imp_left.mpr fun hlarge U hu hsize => ?_
  have hF := MarkedUniform.scale_nonneg N
  have hU : Q * scale N < (U.card:ℝ) := by
    have hsize' : (V.card:ℝ) ≤ 2*(U.card:ℝ) := by exact_mod_cast hsize
    linarith only [not_le.mp hlarge,hsize']
  have hsmall : (factor C + 7) * scale N < (U.card:ℝ) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _) hF) hU
  refine ⟨?_,fun hf => hsmall.not_ge (h₂ he D A hs ht U (hu.trans hv) hf),
    fun hf => hsmall.not_ge (h₃ he D A hs ht U (hu.trans hv) hf)⟩
  intro q W hfit
  by_contra! hfail
  exact hU.not_ge ((h₁ he D A hs ht U (hu.trans hv) q W hfit hfail).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hF))

def Claim (H : ℝ) (k : ℕ) : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ K M : ℝ, 1 ≤ K ∧ 0 < M ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∃ B ⊆ allSmall N, MarkedKernel.cost B ≤ K ∧
        (RemainingCapacity.spread H N (residual C K k N B D A) →
          PatternRemaining.diffuse N (residual C K k N B D A) →
          diffuse N (residual C K k N B D A) →
          ((residual C K k N B D A).card:ℝ) ≤ M * scale N)

theorem exact_remaining {H : ℝ} (hh : 0 ≤ H) {k : ℕ} (hk : 1 ≤ k) :
    Published ↔ Claim H k := by
  rw [PatternRemaining.exact_remaining hh hk]
  constructor
  · intro h C hc
    obtain ⟨K,M,hK,hM,hu⟩ := h C hc
    refine ⟨K,M,hK,hM,?_⟩
    filter_upwards [hu] with N hn
    intro he D A hs ht
    obtain ⟨B,hB,hc',hb⟩ := hn he D A hs ht
    exact ⟨B,hB,hc',fun hs' hd _ => hb hs' hd⟩
  intro h C hc
  obtain ⟨K,M,hK,hM,hu⟩ := h C hc
  obtain ⟨Q,hQ,hv⟩ := alternative hc
  refine ⟨K,max M Q,hK,hM.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hu,hv] with N hn hr
  intro he D A hs ht
  obtain ⟨B,hB,hc',hb⟩ := hn he D A hs ht
  have hsub : residual C K k N B D A ⊆ D ∪ A := fun _ hd => mem_union_left _
    (Restorable.free_iff.mp (rest_sub (mem_filter.mp hd).1)).1
  refine ⟨B,hB,hc',fun hs' hd => ?_⟩
  rcases hr he D A hs ht _ hsub with hq|hq
  · exact hq.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (MarkedUniform.scale_nonneg N))
  exact (hb hs' hd hq).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (MarkedUniform.scale_nonneg N))

end
end ChoiceRemaining
