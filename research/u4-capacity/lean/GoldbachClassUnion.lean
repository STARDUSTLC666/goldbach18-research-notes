import GoldbachLocalChoice

/-!
# Unions of arbitrary sifted progressions up to the squared level

An element may choose its own progression. One and the same exceptional set
pays for all choices, even when many progressions have a common divisor.
-/

namespace ClassUnion
open Filter Finset Real PrimeFamilies ProfileDivisors DivisorMoments
  PeriodicSieve CharacterTransfer SemiprimeReduction SwapAveraging LocalSieve LocalMobius ProfileTransfer LocalTransfer CommonErrors PatternLaw MaskAverage PatternAtoms ClassCapacity MaskCapacity CommonSet CommonAtoms PairedAsymptotic
open scoped Classical
noncomputable section

structure Test (N : ℕ) where
  m : ℕ
  b : ℕ
  J : Finset ℕ
  hm : 1 ≤ m
  hQ : m ≤ level N ^ 2
  ht : tau m ≤ (log N)^22
  eligible : legal N m J

def costOf {N : ℕ} (t : Test N) := miss t.J / t.m.totient
def fits {N : ℕ} (t : Test N) (n : ℕ) := n ≡ t.b [MOD t.m] ∧ rough N t.J n

theorem single {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ t : Test N, (((keep C N D A).filter (fits t)).card:ℝ) ≤ budget C N * costOf t := by
  filter_upwards [CommonRows.progression hc,PatternCost.estimate hc,ProfileSquares.asymptotics]
    with N hr hh hn
  intro he D A hs ht t
  let V := (keep C N D A).filter (fits t)
  rcases V.eq_empty_or_nonempty with hz|⟨b,hb⟩
  · change (V.card:ℝ) ≤ _
    rw [hz,card_empty,Nat.cast_zero]
    exact mul_nonneg (CommonAtoms.nonneg hc hn.2.1)
      (div_nonneg (miss_pos (three he t.eligible)).le (Nat.cast_nonneg _))
  obtain ⟨hm,hb'⟩ := mem_filter.mp hb
  obtain ⟨hS,hgood⟩ := Finset.mem_sdiff.mp hm
  have hsub : V ⊆ row N t.m b t.J (D ∪ A) := by
    intro a ha
    obtain ⟨hm',ha'⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(Finset.mem_sdiff.mp hm').1,ha'.1.trans hb'.1.symm⟩,ha'.2⟩
  have hg : b ∉ bad C N A := fun h => hgood (mem_union_left _ (mem_union_left _ h))
  have hrow := hr he D A hs ht t.m t.hm t.hQ t.ht b (SwapMoment.below hs hS) hg t.J
    t.eligible.1 (fun p h => (t.eligible.2 p h).1) (fun p h => (t.eligible.2 p h).2)
  have hu := hh he t.m t.hm t.J t.eligible ∅ (empty_subset _)
  rw [Finset.sdiff_empty] at hu
  have hc' := hrow.trans (mul_le_mul_of_nonneg_left hu
    (mul_nonneg (CommonRows.positive hc).le (base_nonneg hn.2.1)))
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  rw [costOf,← mul_div_assoc,le_div_iff₀ (unit_pos t.hm),mul_comm]
  exact hc'.trans_eq (by unfold budget factor CleanRows.volume; ring)

def covered (N : ℕ) (U : Finset ℕ) :=
  ∃ (I : Finset ℕ) (t : ℕ → Test N), log N * (∑ i ∈ I, costOf (t i)) ≤ log (log N) ∧
    ∀ n ∈ U, ∃ i ∈ I, fits (t i) n

theorem bound {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ U ⊆ D ∪ A, ∀ (I : Finset ℕ) (t : ℕ → Test N), (∀ n ∈ U, ∃ i ∈ I, fits (t i) n) →
    (U.card:ℝ) ≤ budget C N * (∑ i ∈ I, costOf (t i)) + 7 * unitError N := by
  filter_upwards [single hc,CommonSet.loss hc] with N h hl
  intro he D A hs ht U hu I t hm
  let R := keep C N D A
  let F := fun i => R.filter (fits (t i))
  have hsub : U ⊆ I.biUnion F ∪ ((D ∪ A) \ R) := by
    intro n hn
    obtain ⟨i,hi,h'⟩ := hm n hn
    by_cases hr : n ∈ R
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hr,h'⟩⟩)
    exact mem_union_right _ (Finset.mem_sdiff.mpr ⟨hu hn,hr⟩)
  have h₁ := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_biUnion_le le_rfl))
  have h₂ := Nat.cast_le (α:=ℝ) |>.mpr h₁
  rw [Nat.cast_add,Nat.cast_sum] at h₂
  rw [mul_sum]
  exact h₂.trans (add_le_add (sum_le_sum fun i _ => h he D A hs ht (t i)) (hl D A hs ht))

theorem sharp {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ U ⊆ D ∪ A, covered N U → (U.card:ℝ) ≤ (factor C + 7) * scale N := by
  filter_upwards [bound hc,ProfileSquares.asymptotics] with N h hn
  intro he D A hs ht U hu hf
  obtain ⟨I,t,hμ,hU⟩ := hf
  have h₁ := h he D A hs ht U hu I t hU
  rw [add_mul]
  refine h₁.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left
    (ClassInterval.unit_le hn.2.1 hn.2.2.1) (by norm_num)))
  rw [budget,CleanRows.volume,← base_scale]
  have h₂ := mul_le_mul_of_nonneg_left hμ
    (mul_nonneg (CommonAtoms.positive hc).le (base_nonneg hn.2.1))
  linarith only [h₂]

end
end ClassUnion
