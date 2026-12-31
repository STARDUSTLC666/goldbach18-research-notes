import GoldbachFamily

/-!
# A single exceptional set for all nonnegative divisor weights

Drop the deletions lying in any row with more than twice its reference count,
and keep the balanced strip on the added side. All subsequent weights can be
chosen after seeing the retained set.
-/

namespace CleanRows
open Filter Finset Real ClassCapacity ProfileDivisors ProfileTransfer FractionalCover
  SwapAveraging CharacterTransfer SemiprimeReduction MaskCapacity PairedAsymptotic ReflectedCounts
open scoped Classical
noncomputable section

def loss (N : ℕ) := 12*(N:ℝ)/(log N)^4
def volume (N : ℕ) := base N * log N
def constant (C : ℝ) := 96*coeff (C+259)
def high (C : ℝ) (N : ℕ) (D A : Finset ℕ) :=
  (rows N).filter fun m => 2 * size N m (strip C N A) < size N m D
def bad (C : ℝ) (N : ℕ) (D A : Finset ℕ) :=
  (high C N D A).biUnion fun m => atMod N m D
def keep (C : ℝ) (N : ℕ) (D A : Finset ℕ) :=
  (D \ bad C N D A) ∪ strip C N A

theorem positive {C : ℝ} (hc : 0 ≤ C) : 0 < constant C :=
  mul_pos (by norm_num) (coeff_pos (by positivity))

theorem subset (C : ℝ) (N : ℕ) (D A : Finset ℕ) : keep C N D A ⊆ D ∪ A :=
  union_subset_union sdiff_subset fun _ h => (mem_core.mp h).1

theorem coverage {C R : ℝ} {N : ℕ} {D A : Finset ℕ} (hs : Shape N D A)
    (hl : 1 ≤ level N) (hr : level N ≤ limit C N)
    (ht : ∑ m ∈ Icc 1 (limit C N), error C N D A m ≤ R) :
    (((D ∪ A) \ keep C N D A).card:ℝ) ≤ 3 * R := by
  have hsub : (D ∪ A) \ keep C N D A ⊆ bad C N D A ∪ (A \ strip C N A) := by
    unfold keep
    grind
  have h₀ : ∀ m ∈ Icc 1 (limit C N), 0 ≤ error C N D A m := fun _ _ => abs_nonneg _
  have hb : ((bad C N D A).card:ℝ) ≤ 2 * R := by
    have hI : high C N D A ⊆ Icc 1 (limit C N) :=
      (filter_subset _ _).trans (Icc_subset_Icc_right hr)
    have h₁ : ((bad C N D A).card:ℝ) ≤ ∑ m ∈ high C N D A, size N m D := by
      unfold bad size
      exact_mod_cast (card_biUnion_le (s:=high C N D A) (t:=fun m => atMod N m D))
    refine h₁.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg hI (fun m h _ => h₀ m h)).trans ht) (by norm_num)))
    rw [mul_sum]
    refine sum_le_sum fun m hm => ?_
    have h := (mem_filter.mp hm).2
    unfold error
    linarith only [h,le_abs_self (size N m D - size N m (strip C N A))]
  have ha : ((A \ strip C N A).card:ℝ) ≤ R := by
    refine le_trans ?_ ((single_le_sum h₀ (mem_Icc.mpr ⟨le_rfl,hl.trans hr⟩)).trans ht)
    have hv : strip C N A ⊆ A := fun _ h => (mem_core.mp h).1
    have h : ((A \ strip C N A).card:ℝ) + (strip C N A).card = A.card := by
      rw [← Nat.cast_add,card_sdiff_add_card_eq_card hv]
    simp only [error,size,atMod,fiber,Nat.mod_one,filter_true,hs.2.2.1]
    exact (eq_sub_of_add_eq h).le.trans (le_abs_self _)
  have hh : (((D ∪ A) \ keep C N D A).card:ℝ) ≤
      (bad C N D A).card + ((A \ strip C N A).card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  exact hh.trans ((add_le_add hb ha).trans_eq (by ring))

theorem reference {N m : ℕ} (C : ℝ) (D A : Finset ℕ) (hm : m ∈ rows N) :
    size N m (keep C N D A) ≤ 3 * size N m (strip C N A) := by
  let V := strip C N A
  let U := D \ bad C N D A
  have hsub : atMod N m (keep C N D A) ⊆ atMod N m U ∪ atMod N m V := by
    unfold atMod fiber keep U V
    grind
  have hu : size N m (keep C N D A) ≤ size N m U + size N m V := by
    unfold size
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have hv : size N m U ≤ 2 * size N m V := by
    by_cases h : 2 * size N m V < size N m D
    · have he : atMod N m U = ∅ := by
        apply eq_empty_of_forall_notMem
        intro d hd
        obtain ⟨hd₀,hres⟩ := mem_filter.mp hd
        obtain ⟨hd₁,hd₂⟩ := Finset.mem_sdiff.mp hd₀
        exact hd₂ (mem_biUnion.mpr ⟨m,mem_filter.mpr ⟨hm,h⟩,mem_filter.mpr ⟨hd₁,hres⟩⟩)
      rw [size,he,card_empty,Nat.cast_zero,size]
      positivity
    refine le_trans ?_ (le_of_not_gt h)
    exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sdiff_subset))
  exact hu.trans ((add_le_add_left hv _).trans_eq (by unfold V; ring))

theorem uniform {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      (((D ∪ A) \ keep C N D A).card:ℝ) ≤ loss N ∧
      ∀ m ∈ rows N, (m.totient:ℝ) * size N m (keep C N D A) ≤ constant C * volume N := by
  filter_upwards [AveragedRow.progression (show 0 ≤ C+259 by positivity),
    total_error hc, ProfileSquares.asymptotics, scale_bound C] with N hf ht hn hb
  intro he D A hs htests
  have hl := (positives hn.2.2.1).1
  have hx : (1:ℝ) ≤ level N := by exact_mod_cast hl
  have hr : level N ≤ limit C N := Nat.le_floor
    ((le_self_pow₀ hx (by decide : 4 ≠ 0)).trans (wide_cut hc hn.2.1 (level_power hn.1) hb))
  refine ⟨(coverage hs hl hr (ht D A hs htests)).trans_eq (by unfold loss; ring),fun m hm => ?_⟩
  have hh := hf he m (mem_Icc.mp hm).1 (mem_Icc.mp hm).2 A (fun n h => (hs.2.1 n h).2.1)
  rw [balanced,show C+259+1=C+260 by ring] at hh
  refine (mul_le_mul_of_nonneg_left (reference C D A hm) (Nat.cast_nonneg _)).trans ?_
  unfold constant volume strip
  linarith only [hh]

end
end CleanRows
