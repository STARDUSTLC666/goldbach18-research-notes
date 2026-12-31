import GoldbachPackingStable

/-!
# Keep an almost full option per round without reusing a single edge
-/

namespace PackingMenu
open Finset Real
open scoped Classical
noncomputable section

open PackingEnergy

namespace Menu
variable (M : Menu)

def kept (J : Finset ℕ) (E : ℝ) (P : ℕ → Finset Edge) : Prop :=
  (J : Set ℕ).PairwiseDisjoint P ∧
  ∀ q ∈ J, ∃ i ∈ M.K, P q ⊆ M.F q i ∧ ((M.F q i \ P q).card:ℝ) ≤ E

theorem induction_step {E : ℝ} (he : M.margin E) (J : Finset ℕ) (hJ : J ⊆ M.Q) :
    ∃ P, M.kept J E P ∧ M.stable J (J.biUnion P) := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => ∅,⟨?_,by simp⟩,?_⟩
    · intro i hi
      exact False.elim (notMem_empty i hi)
    · simp [stable,energy,pair,load]
  | @insert q J hq ih =>
    have hs : J ⊆ M.Q := (subset_insert _ _).trans hJ
    obtain ⟨P,⟨hd,hp⟩,hz⟩ := ih hs
    obtain ⟨i,hi,Y,hy,hdis,hb,hnew⟩ := M.extend hs hz he (hJ (mem_insert_self _ _)) hq
    let P' := Function.update P q Y
    have heq (r : ℕ) (hr : r ∈ J) : P' r = P r :=
      Function.update_of_ne (fun he : r = q => hq (he ▸ hr)) _ _
    have heq' : P' q = Y := Function.update_self _ _ _
    refine ⟨P',⟨?_,?_⟩,?_⟩
    · intro r hr s ht hne
      change Disjoint (P' r) (P' s)
      rcases mem_insert.mp hr with rfl|hr'
      · have ht' := (mem_insert.mp ht).resolve_left hne.symm
        rw [heq',heq s ht']
        exact hdis.mono_right (subset_biUnion_of_mem P ht')
      rcases mem_insert.mp ht with rfl|ht'
      · rw [heq r hr',heq']
        exact (hdis.mono_right (subset_biUnion_of_mem P hr')).symm
      rw [heq r hr',heq s ht']
      exact hd hr' ht' hne
    · intro r hr
      rcases mem_insert.mp hr with rfl|hr'
      · rw [heq']
        exact ⟨i,hi,hy,hb⟩
      rw [heq r hr']
      exact hp r hr'
    · have hsame : J.biUnion P' = J.biUnion P := biUnion_congr rfl heq
      rw [biUnion_insert,heq',hsame]
      exact hnew

theorem select {E : ℝ} (he : M.margin E) : ∃ P, M.kept M.Q E P := by
  obtain ⟨P,h,_⟩ := M.induction_step he M.Q (Subset.refl _)
  exact ⟨P,h⟩

end Menu
end
end PackingMenu
