import GoldbachVisible

/-!
# Split a common covering list at a single pivotal entry

The two finite sets need not have the same size. A member may have
more than one divisor in the list, but is counted at most once per side.
-/

namespace PartialCover
open Filter Finset Real ClassCapacity ProfileDivisors ProfileTransfer
  SwapAveraging CharacterTransfer SemiprimeReduction MaskCapacity PairedAsymptotic
  ReflectedCounts FractionalCover TwistLevels TwistStats CrossCover Restorable NeighborRows
open scoped Classical
noncomputable section

theorem pivot {f : Finset ℕ → Prop} (h : ¬ f ∅)
    (T : Finset ℕ) (ht : f T) :
    ∃ P ⊆ T, ∃ p ∈ P, f P ∧ ¬ f (P.erase p) := by
  induction T using Finset.induction_on with
  | empty => exact (h ht).elim
  | @insert p S hp ih =>
    by_cases hf : f S
    · obtain ⟨P,hP,r,hr,h₁,h₂⟩ := ih hf
      exact ⟨P,hP.trans (subset_insert _ _),r,hr,h₁,h₂⟩
    exact ⟨insert p S,Subset.rfl,p,mem_insert_self _ _,ht,by rwa [erase_insert hp]⟩

theorem split_count {N : ℕ} {T S : Finset ℕ} (hc : TagCover.covers N T S)
    (P : Finset ℕ) : (S.card:ℝ) ≤ cardinal N P S + cardinal N (T \ P) S := by
  have hsub : S ⊆ TagCover.tagged N P S ∪ TagCover.tagged N (T \ P) S := by
    intro n hn
    obtain ⟨p,hp,hd⟩ := hc n hn
    by_cases h : p ∈ P
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,p,h,hd⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hn,p,mem_sdiff.mpr ⟨hp,h⟩,hd⟩)
  unfold cardinal
  exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)

theorem bisect {N : ℕ} {T D A : Finset ℕ}
    (hd : TagCover.covers N T D) (ha : TagCover.covers N T A) :
    ∃ P ⊆ T, ∃ Q ⊆ T, (P ∩ Q).card ≤ 1 ∧
      (D.card:ℝ)/2 ≤ cardinal N P D ∧ (A.card:ℝ)/2 ≤ cardinal N Q A := by
  by_cases he : D = ∅
  · exact ⟨∅,empty_subset _,T,Subset.rfl,by simp,by simp [he,cardinal,TagCover.tagged],
      by rw [cardinal,TagCover.full ha]; linarith [Nat.cast_nonneg (α:=ℝ) A.card]⟩
  by_cases he' : A = ∅
  · exact ⟨T,Subset.rfl,∅,empty_subset _,by simp,
      by rw [cardinal,TagCover.full hd]; linarith [Nat.cast_nonneg (α:=ℝ) D.card],
      by simp [he',cardinal,TagCover.tagged]⟩
  let f := fun P => (D.card:ℝ)/2 ≤ cardinal N P D ∨ (A.card:ℝ)/2 ≤ cardinal N P A
  have h₁ : 0 < (D.card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr he)
  have h₂ : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr he')
  have h₀ : ¬f ∅ := by
    simp [f,cardinal,TagCover.tagged,h₁,h₂]
  have ht : f T := Or.inl (by rw [cardinal,TagCover.full hd]; linarith)
  obtain ⟨P,hp,p,_,hyes,hno⟩ := pivot h₀ T ht
  let Q := T \ P.erase p
  have hq : Q ⊆ T := sdiff_subset
  have hs : P ∩ Q ⊆ {p} := by
    intro x hx
    obtain ⟨hx₁,hx₂⟩ := mem_inter.mp hx
    exact mem_singleton.mpr (by
      by_contra hn
      exact (mem_sdiff.mp hx₂).2 (mem_erase.mpr ⟨hn,hx₁⟩))
  have hc := (card_le_card hs).trans (card_singleton _).le
  have hD : (D.card:ℝ)/2 ≤ cardinal N Q D := by
    have hh := lt_of_not_ge (fun h => hno (Or.inl h))
    unfold Q
    linarith only [hh,split_count hd (P.erase p)]
  have hA : (A.card:ℝ)/2 ≤ cardinal N Q A := by
    have hh := lt_of_not_ge (fun h => hno (Or.inr h))
    unfold Q
    linarith only [hh,split_count ha (P.erase p)]
  rcases hyes with hh|hh
  · exact ⟨P,hp,Q,hq,hc,hh,hA⟩
  exact ⟨Q,hq,P,hp,by rwa [inter_comm],hD,hh⟩

end
end PartialCover
