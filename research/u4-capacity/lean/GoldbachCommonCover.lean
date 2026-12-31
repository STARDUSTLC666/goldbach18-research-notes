import GoldbachCommonAtoms

/-!
# Arbitrarily many tests may share a single additive error

The sum of the heights of the weights is unrestricted. Only the reference
mean and the pointwise coverage on the target subset enter the bound.
-/

namespace CommonCover
open Filter Finset Real PrimeFamilies ProfileDivisors DivisorMoments
  PeriodicSieve CharacterTransfer SemiprimeReduction SwapAveraging LocalSieve LocalMobius ProfileTransfer LocalTransfer CommonErrors PatternLaw MaskAverage PatternAtoms ClassCapacity MaskCapacity CommonSet CommonAtoms PairedAsymptotic PatternMix
open scoped Classical
noncomputable section

def covered (N : ℕ) (U : Finset ℕ) : Prop :=
  ∃ (I : Finset ℕ) (t : ℕ → Probe N), (∀ i ∈ I, usable N (t i).q) ∧
    log N * ∑ i ∈ I, PatternMix.mean (t i) ≤ log (log N) ∧
    ∀ n ∈ U, 1 ≤ ∑ i ∈ I, PatternMix.value (t i) n

theorem single {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ t : Probe N, usable N t.q →
    ∑ n ∈ keep C N D A, PatternMix.value t n ≤ budget C N * PatternMix.mean t := by
  filter_upwards [witness hc,ProfileSquares.asymptotics] with N h hn
  intro he D A hs ht t hq
  let R := keep C N D A
  have hv (n : ℕ) (h' : n ∈ R) := h he D A hs ht n h' t.q hq t.W t.hw
  have hh : ∀ v ∈ space t.q t.W, ((PatternAtoms.fiber N t.q t.W v R).card:ℝ) ≤
      budget C N * atom t.q t.W v := by
    intro v hval
    rcases (PatternAtoms.fiber N t.q t.W v R).eq_empty_or_nonempty with hz|⟨n,h'⟩
    · rw [hz,card_empty,Nat.cast_zero]
      exact mul_nonneg (CommonAtoms.nonneg hc hn.2.1) (atom_pos he t.hq t.hw hval).le
    obtain ⟨hr,heq⟩ := mem_filter.mp h'
    rw [← heq]
    exact (Nat.cast_le.mpr (card_le_card
      (filter_subset_filter _ (show R ⊆ D ∪ A from sdiff_subset)))).trans (hv n hr).2
  rw [← sum_fiberwise_of_maps_to (fun n h => (hv n h).1),PatternMix.mean,mul_sum]
  refine sum_le_sum fun v h' => ?_
  unfold PatternMix.value
  rw [sum_congr rfl (fun n h => congrArg t.weight (mem_filter.mp h).2),
    sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hh v h') (t.lower v)

theorem fractional {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ U ⊆ D ∪ A, ∀ (I : Finset ℕ) (t : ℕ → Probe N), (∀ i ∈ I, usable N (t i).q) →
    (∀ n ∈ U, 1 ≤ ∑ i ∈ I, PatternMix.value (t i) n) →
    (U.card:ℝ) ≤ budget C N * (∑ i ∈ I, PatternMix.mean (t i)) + 7 * unitError N := by
  filter_upwards [single hc,CommonSet.loss hc] with N h hl
  intro he D A hs ht U hu I t hq hU
  let R := keep C N D A
  have h₀ : U ⊆ (U ∩ R) ∪ ((D ∪ A) \ R) := by grind
  have hc' : (U.card:ℝ) ≤ ((U ∩ R).card:ℝ) + (((D ∪ A) \ R).card:ℝ) := by
    exact_mod_cast (card_le_card h₀).trans (card_union_le _ _)
  refine hc'.trans (add_le_add ?_ (hl D A hs ht))
  rw [← mul_one ((U ∩ R).card:ℝ),← nsmul_eq_mul,← sum_const,mul_sum]
  refine (sum_le_sum fun n hn => hU n (mem_inter.mp hn).1).trans ?_
  rw [sum_comm]
  exact sum_le_sum fun i hi => (sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun n _ _ => (t i).lower (sample N (t i).q (t i).W n))).trans
      (h he D A hs ht (t i) (hq i hi))

theorem sharp {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ U ⊆ D ∪ A, covered N U → (U.card:ℝ) ≤ (factor C + 7) * scale N := by
  filter_upwards [fractional hc,ProfileSquares.asymptotics] with N h hn
  intro he D A hs ht U hu hf
  obtain ⟨I,t,hq,hμ,hU⟩ := hf
  have h₁ := h he D A hs ht U hu I t hq hU
  rw [add_mul]
  refine h₁.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left
    (ClassInterval.unit_le hn.2.1 hn.2.2.1) (by norm_num)))
  rw [budget,CleanRows.volume,← base_scale]
  have h₂ := mul_le_mul_of_nonneg_left hμ
    (mul_nonneg (CommonAtoms.positive hc).le (base_nonneg hn.2.1))
  linarith only [h₂]

end
end CommonCover
