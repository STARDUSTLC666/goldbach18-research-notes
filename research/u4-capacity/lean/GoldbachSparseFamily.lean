import GoldbachSparseMatch

/-!
# Iterating the matching while forbidding all previously used edges
-/

namespace SparseFamily
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open SparseMatch PairedAsymptotic

abbrev Round := ℕ × ℕ

def fee (C : ℝ) (N K : ℕ) (j : Round) :=
  4*sqrt j.1*tolerance C N + j.1*(K:ℝ)

def valid (C : ℝ) (N K : ℕ) (D A : Finset ℕ) (j : Round)
    (U : Finset ℕ) (f : ℕ → ℕ) : Prop :=
  U ⊆ D ∧ Set.InjOn f (U : Set ℕ) ∧ (∀ d ∈ U, f d ∈ A ∧ d ≡ f d [MOD j.1]) ∧
    ((D \ U).card:ℝ) ≤ fee C N K j

def separate (I : Finset Round) (U : Round → Finset ℕ) (f : Round → ℕ → ℕ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ d ∈ U i, d ∈ U j → f i d ≠ f j d

theorem build {C : ℝ} {N K : ℕ} {D A : Finset ℕ}
    (hc : 0 ≤ C) (hl : 1 ≤ log N) (hs : Shape N D A) (ht : Tests C N D A)
    (I : Finset Round) (hk : I.card ≤ K)
    (hi : ∀ i ∈ I, 0 < i.1 ∧ (i.1:ℝ) ≤ sqrt N) :
    ∃ U : Round → Finset ℕ, ∃ f : Round → ℕ → ℕ,
      (∀ i ∈ I, valid C N K D A i (U i) (f i)) ∧ separate I U f := by
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅,fun _ => id,by simp,by simp [separate]⟩
  | @insert i I hne ih =>
    have hk' := (card_le_card (subset_insert i I)).trans hk
    obtain ⟨U,f,hv,hd⟩ := ih hk' (fun j hj => hi j (mem_insert_of_mem hj))
    let F := fun d => I.image (fun j => f j d)
    obtain ⟨hq,hq'⟩ := hi i (mem_insert_self _ _)
    obtain ⟨V,hV,g,hg,he⟩ := exists_matching hc hl hs ht hq hq' F
      (fun _ => card_image_le.trans hk')
    have hex (d : ℕ) (hd' : d ∈ V) (j : Round) (hj : j ∈ I) : g d ≠ f j d := by
      intro hh
      exact (hg.2 d hd').2.2 (mem_image.mpr ⟨j,hj,hh.symm⟩)
    let U' (j : Round) := if j = i then V else U j
    let f' (j : Round) := if j = i then g else f j
    have hu (j : Round) (hj : j ∈ I) : U' j = U j := ite_eq_right (show j ≠ i from
      fun h => hne (h ▸ hj))
    have hf (j : Round) (hj : j ∈ I) : f' j = f j := ite_eq_right (show j ≠ i from
      fun h => hne (h ▸ hj))
    have hu' : U' i = V := by simp [U']
    have hf' : f' i = g := by simp [f']
    refine ⟨U',f',?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with h|h
      · rw [h,hu',hf']
        exact ⟨hV,hg.1,fun d h => ⟨(hg.2 d h).1,(hg.2 d h).2.1⟩,he⟩
      rw [hu j h,hf j h]
      exact hv j h
    · intro j hj k hk hjk
      rcases mem_insert.mp hj with h|h <;> rcases mem_insert.mp hk with h'|h'
      · exact False.elim (hjk (h.trans h'.symm))
      · rw [h,hu',hf',hf k h']
        exact fun d hd _ => hex d hd k h'
      · rw [h',hu',hf',hf j h]
        exact fun d _ hd => (hex d hd j h).symm
      rw [hu j h,hu k h',hf j h,hf k h']
      exact hd j h k h' hjk

def packed (I : Finset Round) (D A : Finset ℕ) (f : Round → ℕ → ℕ) : Prop :=
  (∀ i ∈ I, Set.InjOn (f i) (D : Set ℕ) ∧ ∀ d ∈ D, f i d ∈ A ∧ d ≡ f i d [MOD i.1]) ∧
    ∀ d ∈ D, Set.InjOn (fun i => f i d) (I : Set Round)

theorem common {C : ℝ} {N K : ℕ} {D A : Finset ℕ}
    (hc : 0 ≤ C) (hl : 1 ≤ log N) (hs : Shape N D A) (ht : Tests C N D A)
    (I : Finset Round) (hk : I.card ≤ K)
    (hi : ∀ i ∈ I, 0 < i.1 ∧ (i.1:ℝ) ≤ sqrt N) :
    ∃ V ⊆ D, ((D \ V).card:ℝ) ≤ (∑ i ∈ I, fee C N K i) ∧
      ∃ f, packed I V A f := by
  obtain ⟨U,f,hv,hd⟩ := build hc hl hs ht I hk hi
  let W := I.biUnion (fun i => D \ U i)
  let V := D \ W
  have hv' (i : Round) (hi : i ∈ I) : V ⊆ U i := by
    intro d h
    obtain ⟨hd,hn⟩ := mem_sdiff.mp h
    by_contra h'
    exact hn (mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨hd,h'⟩⟩)
  refine ⟨V,sdiff_subset,?_,f,?_,?_⟩
  · have h₁ : D \ V ⊆ W := by
      unfold V
      grind
    have h₂ := (card_le_card h₁).trans card_biUnion_le
    refine le_trans ?_ (sum_le_sum (fun i h => (hv i h).2.2.2))
    exact_mod_cast h₂
  · intro i h
    exact ⟨(hv i h).2.1.mono (fun _ hm => hv' i h hm),fun d hm =>
      (hv i h).2.2.1 d (hv' i h hm)⟩
  · intro d hm i hi j hj he
    by_contra hn
    exact hd i hi j hj hn d (hv' i hi hm) (hv' j hj hm) he

end
end SparseFamily
