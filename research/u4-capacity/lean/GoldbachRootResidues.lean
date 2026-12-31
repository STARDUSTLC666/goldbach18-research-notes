import GoldbachRootLengths

/-!
# Raw residue matching at the top of the range
-/

namespace RootResidues
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open RootLengths ProfileMatching

/- Setting the first argument of label to zero turns its second component
   into a constant. The actual endpoints of the matching still lie below N. -/
theorem pure (q n : ℕ) : label 0 q n = (n % q, part 0 0) := by simp [label]

theorem cells {q : ℕ} (hq : 0 < q) (T : Finset (ℕ × ℕ)) (U : Finset ℕ) :
    cell 0 q T U = U.filter fun a => a % q ∈ (range q).filter fun r => (r,part 0 0) ∈ T := by
  ext n
  simp [cell,pure,Nat.mod_lt n hq]

theorem events {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ q ∈ moduli N, ∀ D A : Finset ℕ,
    Shape N D A → Tests C N D A → ∀ T : Finset (ℕ × ℕ),
      ((cell 0 q T D).card:ℝ) ≤ (cell 0 q T (balanced C N A)).card + 4 * unitError N := by
  filter_upwards [LongProfile.payment hc,ProfileTransfer.payment hc,ProfileSquares.asymptotics]
    with N h hp hn
  intro q hq D A hs ht T
  obtain ⟨h₁,h₂⟩ := valid hq
  have hx : (1:ℝ) ≤ level N := by exact_mod_cast (positives hn.2.2.1).1
  have hu := (abs_le.mp (RootTransfer.union hc hn.2.1 hs ht h₁ h₂
    ((range q).filter fun r => (r,part 0 0) ∈ T))).2
  rw [← cells h₁,← cells h₁] at hu
  have hb : 0 ≤ tolerance C N := by
    unfold tolerance
    have := hn.2.1
    positivity
  have hm : 4 * sqrt q * tolerance C N ≤ 2 * unitError N := by
    refine le_trans ?_ h
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sqrt_le_sqrt h₂)
      (by norm_num)) hb).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hx))
  have hsub : cell 0 q T A ⊆ cell 0 q T (balanced C N A) ∪ (A \ balanced C N A) := by
    unfold cell
    grind
  have hw := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hsub).trans (card_union_le _ _))
  rw [Nat.cast_add] at hw
  linarith only [hu,hm,hw,hp.2 D A hs ht]

theorem hall {N q : ℕ} {D U : Finset ℕ} {b : ℝ}
    (hu : ∀ a ∈ U, a < N) (hb : 0 ≤ b)
    (he : ∀ T : Finset (ℕ × ℕ), ((cell 0 q T D).card:ℝ) ≤ (cell 0 q T U).card + b) :
    ∃ V ⊆ D, ((D \ V).card:ℝ) ≤ b ∧ ∃ g : ℕ → ℕ, Set.InjOn g (V : Set ℕ) ∧
      ∀ d ∈ V, g d ∈ U ∧ label 0 q d = label 0 q (g d) := by
  let P := Ico N (N + ⌊b⌋₊)
  have hp : P.card = ⌊b⌋₊ := by simp [P]
  let family (d : ↥D) := (U.filter fun a => label 0 q d = label 0 q a) ∪ P
  have enough (s : Finset ↥D) : s.card ≤ (s.biUnion family).card := by
    rcases eq_empty_or_nonempty s with rfl|⟨d₀,hd₀⟩
    · simp
    let T := s.image (fun d : ↥D => label 0 q d)
    have hi : s.card ≤ (cell 0 q T D).card := by
      apply card_le_card_of_injOn (fun d : ↥D => d.val)
      · intro d hd
        exact mem_filter.mpr ⟨d.property,mem_image_of_mem (fun d : ↥D => label 0 q d) hd⟩
      · exact Subtype.val_injective.injOn
    have hdis : Disjoint (cell 0 q T U) P := by
      refine disjoint_left.mpr (fun a ha ha' => ?_)
      exact (hu a (mem_filter.mp ha).1).not_ge (mem_Ico.mp ha').1
    have hsub : cell 0 q T U ∪ P ⊆ s.biUnion family := by
      intro a ha
      rcases mem_union.mp ha with h|h
      · obtain ⟨haU,hT⟩ := mem_filter.mp h
        obtain ⟨d,hd,heq⟩ := mem_image.mp hT
        exact mem_biUnion.mpr ⟨d,hd,mem_union_left _ (mem_filter.mpr ⟨haU,heq⟩)⟩
      · exact mem_biUnion.mpr ⟨d₀,hd₀,mem_union_right _ h⟩
    refine (hi.trans (rounded (he T))).trans ?_
    simpa only [card_union_of_disjoint hdis,hp] using card_le_card hsub
  obtain ⟨f,hf,hmem⟩ := (all_card_le_biUnion_card_iff_exists_injective family).mp enough
  let g (d : ℕ) := if hd : d ∈ D then f ⟨d,hd⟩ else 0
  have hg : Set.InjOn g (D : Set ℕ) := by
    intro x hx y hy heq
    change x ∈ D at hx
    change y ∈ D at hy
    simp only [g,dite_eq_left hx,dite_eq_left hy] at heq
    exact congrArg Subtype.val (hf heq)
  have hm (d : ℕ) (hd : d ∈ D) : (g d ∈ U ∧ label 0 q d = label 0 q (g d)) ∨ g d ∈ P := by
    simpa only [family,mem_union,mem_filter,g,dite_eq_left hd] using hmem ⟨d,hd⟩
  let V := D.filter (fun d => g d < N)
  have hv : V ⊆ D := filter_subset _ _
  refine ⟨V,hv,?_,g,hg.mono (by exact_mod_cast hv),?_⟩
  · have hi : (D \ V).card ≤ P.card := by
      apply card_le_card_of_injOn g _ (hg.mono (fun _ h => (Finset.mem_sdiff.mp h).1))
      intro d hd
      obtain ⟨hd₁,hd₂⟩ := Finset.mem_sdiff.mp hd
      exact (hm d hd₁).resolve_left (fun h => hd₂ (mem_filter.mpr ⟨hd₁,hu _ h.1⟩))
    rw [hp] at hi
    exact (Nat.cast_le.mpr hi).trans (Nat.floor_le hb)
  · intro d hd
    obtain ⟨hd₁,hd₂⟩ := mem_filter.mp hd
    exact (hm d hd₁).resolve_right (fun h => hd₂.not_ge (mem_Ico.mp h).1)

end
end RootResidues
