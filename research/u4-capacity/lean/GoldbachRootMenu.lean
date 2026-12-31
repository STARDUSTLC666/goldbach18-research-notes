import GoldbachRootOptions

/-!
# A supply of disjoint matchings within each individual modulus
-/

namespace RootMenu
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open RootLengths RootOptions PackingMenu

def validPair (C : ℝ) (N q : ℕ) (D A : Finset ℕ) (e : Edge) :=
  e.1 ∈ D ∧ e.2 ∈ balanced C N A ∧ e.1 ≡ e.2 [MOD q] ∧
    (LongProfile.allowed N q → part N (N-e.1) = part N (N-e.2))

def matching (C : ℝ) (N q : ℕ) (D A : Finset ℕ) (P : Finset Edge) : Prop :=
  Set.InjOn Prod.fst (P : Set Edge) ∧ Set.InjOn Prod.snd (P : Set Edge) ∧
    ∀ e ∈ P, validPair C N q D A e

theorem restrict {C : ℝ} {N q : ℕ} {D A : Finset ℕ} {P U : Finset Edge}
    (h : matching C N q D A P) (hs : U ⊆ P) : matching C N q D A U :=
  ⟨h.1.mono (fun _ he => hs he),h.2.1.mono (fun _ he => hs he),fun e he => h.2.2 e (hs he)⟩

theorem edge_bound {C : ℝ} {N q : ℕ} {D A : Finset ℕ} {P : Finset Edge}
    (h : matching C N q D A P) : P.card ≤ D.card :=
  card_le_card_of_injOn Prod.fst (fun e he => (h.2.2 e he).1) h.1

theorem copies {C : ℝ} {N q : ℕ} {D A V : Finset ℕ} {g : ℕ → ℕ}
    (hs : Shape N D A) (hv : reliable C (index N q) N q D A V g)
    (I : Finset ℕ) (hi : I ⊆ LongPacking.list N) :
    ∃ f : ℕ → ℕ → ℕ, (∀ i ∈ I,
        Set.BijOn (f i) (D : Set ℕ) (A : Set ℕ) ∧
        ∀ d ∈ V, validPair C N q D A (d,f i d)) ∧
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ d ∈ V, f i d ≠ f j d := by
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ _ => 0,by simp⟩
  | @insert i I hnew ih =>
    have hsub : I ⊆ LongPacking.list N := (subset_insert _ _).trans hi
    obtain ⟨f,hf,hd⟩ := ih hsub
    have hu : balanced C N A ⊆ A := fun _ ha => (mem_core.mp ha).1
    obtain ⟨p,hp,hp'⟩ := ProfileAvoid.reassign hs.2.2.1 hv.1 hu hv.2.2.1
      (N:=index N q) (q:=q) (I:=I) (f:=f)
      (fun d h => (hv.2.2.2 d h).1)
      (fun d h => (Nat.mul_le_mul_left 2 (card_le_card hsub)).trans (hv.2.2.2 d h).2)
      (fun j hj => (hf j hj).1.injOn)
    refine ⟨Function.update f i p,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj'
      · rw [Function.update_self]
        refine ⟨hp,fun d h => ?_⟩
        obtain ⟨ha,he,_⟩ := hp' d h
        obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
        refine ⟨hv.1 h,ha,h₁,fun hh => ?_⟩
        simpa only [index,ite_eq_left hh] using h₂
      rw [Function.update_of_ne (show j ≠ i from fun he => hnew (he ▸ hj'))]
      exact hf j hj'
    · intro j hj k hk hne d h
      by_cases he : j = i
      · subst j
        rw [Function.update_self,Function.update_of_ne hne.symm]
        exact (hp' d h).2.2 k ((mem_insert.mp hk).resolve_left hne.symm)
      have hj' := (mem_insert.mp hj).resolve_left he
      by_cases he' : k = i
      · subst k
        rw [Function.update_self,Function.update_of_ne he]
        exact ((hp' d h).2.2 j hj').symm
      rw [Function.update_of_ne he,Function.update_of_ne he']
      exact hd j hj' k ((mem_insert.mp hk).resolve_left he') hne d h

theorem supply {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ q ∈ moduli N, ∃ F : ℕ → Finset Edge,
      (∀ i ∈ LongPacking.list N, matching C N q D A (F i) ∧
        (D.card:ℝ) ≤ (F i).card + 670 * log N * unitError N) ∧
      ∀ i ∈ LongPacking.list N, ∀ j ∈ LongPacking.list N, i ≠ j → Disjoint (F i) (F j) := by
  filter_upwards [feasible hc] with N h
  intro D A hs ht q hq
  obtain ⟨V,g,hv⟩ := h D A hs ht q hq
  obtain ⟨f,hf,hd⟩ := copies hs hv _ (Subset.refl _)
  let F (i : ℕ) := V.image fun d => (d,f i d)
  refine ⟨F,?_,?_⟩
  · intro i hi
    have hj : Set.InjOn (fun d => (d,f i d)) (V : Set ℕ) :=
      fun _ _ _ _ he => (Prod.mk.inj he).1
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro e he e' he' heq
      obtain ⟨d,_,rfl⟩ := mem_image.mp he
      obtain ⟨d',_,rfl⟩ := mem_image.mp he'
      exact congrArg (fun n => (n,f i n)) heq
    · intro e he e' he' heq
      obtain ⟨d,h₁,rfl⟩ := mem_image.mp he
      obtain ⟨d',h₂,rfl⟩ := mem_image.mp he'
      exact congrArg (fun n => (n,f i n)) ((hf i hi).1.injOn (hv.1 h₁) (hv.1 h₂) heq)
    · intro e he
      obtain ⟨d,h₁,rfl⟩ := mem_image.mp he
      exact (hf i hi).2 d h₁
    · unfold F
      rw [card_image_of_injOn hj]
      have hu : ((D \ V).card:ℝ) + V.card = D.card := by
        exact_mod_cast card_sdiff_add_card_eq_card hv.1
      linarith only [hu,hv.2.1]
  · intro i hi j hj hne
    refine disjoint_left.mpr fun e he he' => ?_
    obtain ⟨d,h₁,rfl⟩ := mem_image.mp he
    obtain ⟨d',_,hh⟩ := mem_image.mp he'
    obtain ⟨rfl,he⟩ := Prod.mk.inj hh
    exact hd i hi j hj hne _ h₁ he.symm

end
end RootMenu
