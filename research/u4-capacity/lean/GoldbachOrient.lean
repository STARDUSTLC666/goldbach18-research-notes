import GoldbachBoundary

/-!
# Hit each prime pair exactly once, including the diagonal
-/

namespace OrientedRepair
open Finset Real RoundTests RoundRepair RoundApply ResidueSwap SwapAveraging PairedBound
  TwistLevels CharacterTransfer SemiprimeReduction
open scoped Classical
noncomputable section

def high (N : ℕ) := (representations N).filter fun p => N ≤ 2*p

theorem high_sub (N : ℕ) : high N ⊆ representations N := filter_subset _ _

theorem reflected {N p : ℕ} (hp : p ∈ representations N) :
    N-p ∈ representations N ∧ p < N := by
  obtain ⟨h,hq⟩ := mem_filter.mp hp
  obtain ⟨hl,hp'⟩ := mem_filter.mp h
  obtain ⟨h₁,h₂⟩ := mem_Ioo.mp hl
  exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioo.mpr ⟨hq.one_lt,by omega⟩,hq⟩,
    by rwa [show N-(N-p) = p by omega]⟩,h₂⟩

theorem high_cost (N : ℕ) : 2*(high N).card ≤ (representations N).card + 1 := by
  let U := (high N).erase (N/2)
  have hh {p : ℕ} (hp : p ∈ U) : N-p ∈ representations N \ high N ∧ p < N := by
    obtain ⟨hn,h⟩ := mem_erase.mp hp
    obtain ⟨hm,ht⟩ := mem_filter.mp h
    obtain ⟨hr,hl⟩ := reflected hm
    exact ⟨mem_sdiff.mpr ⟨hr,fun hv => by have := (mem_filter.mp hv).2; omega⟩,hl⟩
  have hu : U.card ≤ (representations N \ high N).card :=
    card_le_card_of_injOn (fun p => N-p) (fun _ h => (hh h).1)
      (fun _ h _ h' he => by have := (hh h).2; have := (hh h').2; dsimp at he; omega)
  have hx : (high N).card ≤ U.card+1 := by
    by_cases hn : N/2 ∈ high N
    · unfold U; rw [card_erase_add_one hn]
    simp [U,erase_eq_of_notMem hn]
  have hc := card_sdiff_add_card_eq_card (high_sub N)
  omega

theorem minimum {N : ℕ} {D A : Finset ℕ} (hs : Shape N D A) :
    (high N).card ≤ (D ∩ representations N).card := by
  let f := fun p => if p ∈ D then p else N-p
  have hm {p : ℕ} (hp : p ∈ high N) : f p ∈ D ∩ representations N := by
    have h := high_sub N hp
    obtain ⟨hr,hl⟩ := reflected h
    by_cases hd : p ∈ D
    · simpa [f,hd] using h
    have hn : N-p ∈ D := by
      by_contra h'
      exact hs.2.2.2 p (mem_union_left _ (mem_sdiff.mpr ⟨(mem_filter.mp h).1,hd⟩))
        (N-p) (mem_union_left _ (mem_sdiff.mpr ⟨(mem_filter.mp hr).1,h'⟩)) (by omega)
    simpa [f,hd] using mem_inter.mpr ⟨hn,hr⟩
  refine card_le_card_of_injOn f (fun _ h => hm h) ?_
  intro p hp q hq he
  have h₁ := (mem_filter.mp hp).2
  have h₂ := (mem_filter.mp hq).2
  have h₃ := (reflected (high_sub N hp)).2
  have h₄ := (reflected (high_sub N hq)).2
  unfold f at he
  split_ifs at he <;> omega

theorem shape_high {N : ℕ} {D A : Finset ℕ} (hd : D ⊆ original N)
    (ha : ∀ a ∈ A, safe N a) (he : D.card = A.card) (hr : high N ⊆ D) :
    Shape N D A := by
  refine ⟨fun p h => ⟨(mem_filter.mp (hd h)).2,(mem_Ioo.mp (mem_filter.mp (hd h)).1).2⟩,?_,he,?_⟩
  · intro a h
    obtain ⟨h₁,h₂,h₃,_⟩ := ha a h
    exact ⟨h₁,by omega,h₃⟩
  intro _ x hx y hy hxy
  rcases mem_union.mp hx with hp|hp <;> rcases mem_union.mp hy with hq|hq
  · obtain ⟨hm,hn⟩ := mem_sdiff.mp hp
    obtain ⟨hu,hv⟩ := mem_sdiff.mp hq
    by_cases hb : N ≤ 2*x
    · exact hn (hr (mem_filter.mpr ⟨mem_filter.mpr ⟨hm,by
        rw [show N-x=y by omega]; exact (mem_filter.mp hu).2⟩,hb⟩))
    exact hv (hr (mem_filter.mpr ⟨mem_filter.mpr ⟨hu,by
      rw [show N-y=x by omega]; exact (mem_filter.mp hm).2⟩,by omega⟩))
  · have h := (ha y hq).2.2.2
    rw [show N-y=x by omega] at h
    exact h (mem_filter.mp (mem_sdiff.mp hp).1).2
  · have h := (ha x hp).2.2.2
    rw [show N-x=y by omega] at h
    exact h (mem_filter.mp (mem_sdiff.mp hq).1).2
  · have := (ha x hp).2.1
    have := (ha y hq).2.1
    omega

end
end OrientedRepair
