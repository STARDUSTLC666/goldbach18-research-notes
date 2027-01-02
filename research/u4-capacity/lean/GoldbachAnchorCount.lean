import GoldbachAnchorResidual

/-!
# Exact accounting by residual entries and occupied complementary pairs
-/

namespace AnchorCount
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open AnchorPack AnchorLine AnchorDepth AnchorResidual CensusRows CensusScreen

def maximum (C : ℝ) (N : ℕ) := AnchorResidual.value C N + (slots C N).card
def used (C : ℝ) (N : ℕ) (A : Finset ℕ) := (A \ rest C N).image (EchoCap.key N)
def missing (C : ℝ) (N : ℕ) (A : Finset ℕ) := slots C N \ used C N A

variable {C : ℝ} {N x y : ℕ} {A : Finset ℕ}

theorem member : x ∈ coreSet C N ↔ deep C N x :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨h.1,h⟩⟩

theorem key_same (hx : x < N) (hy : y < N) : EchoCap.key N x = EchoCap.key N y ↔
    x = y ∨ x+y = N := by unfold EchoCap.key;omega

theorem inj (h : clean N A) : Set.InjOn (EchoCap.key N) (A : Set ℕ) := by
  intro x hx y hy he
  exact ((key_same (mem_Ioo.mp (mem_filter.mp (h.1 hx)).1).2
    (mem_Ioo.mp (mem_filter.mp (h.1 hy)).1).2).mp he).resolve_right (h.2 x hx y hy)

theorem sub (h : clean N A) : used C N A ⊆ slots C N := by
  intro k hk
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
  obtain ⟨hx,he⟩ := mem_sdiff.mp hx
  by_cases hd : deep C N x
  · exact mem_image.mpr ⟨x,member.mpr hd,rfl⟩
  have ht : deep C N (N-x) := of_not_not (fun hv =>
    he (mem_filter.mpr ⟨h.1 hx,Or.inr ⟨hd,hv⟩⟩))
  have hl := (mem_Ioo.mp (mem_filter.mp (h.1 hx)).1).2
  exact mem_image.mpr ⟨N-x,member.mpr ht,by unfold EchoCap.key;omega⟩

theorem accounting (h : Fits C N A) :
    (A ∩ rest C N).card ≤ AnchorResidual.value C N ∧
    A.card + (missing C N A).card +
      (AnchorResidual.value C N - (A ∩ rest C N).card) = maximum C N := by
  have hv := AnchorResidual.size (C:=C) (N:=N) (A:=A ∩ rest C N)
    ⟨AnchorPack.monotone h inter_subset_left,inter_subset_right⟩
  have hx : (used C N A).card = (A \ rest C N).card := card_image_of_injOn
    ((inj h.1).mono (show (↑(A \ rest C N) : Set ℕ) ⊆ A from fun _ h => (mem_sdiff.mp h).1))
  have ht := card_sdiff_add_card_eq_card (sub (C:=C) h.1)
  have hu := card_sdiff_add_card_inter A (rest C N)
  refine ⟨hv,?_⟩
  unfold missing maximum
  omega

theorem bound (h : Fits C N A) : A.card + (missing C N A).card ≤ maximum C N :=
  (Nat.le_add_right _ _).trans_eq (accounting h).2

theorem choose (C : ℝ) (N : ℕ) :
    ∃ B, (∀ x ∈ B, deep C N x) ∧ clean N B ∧ B.card = (slots C N).card := by
  have hs (k : ℕ) : ∃ x : ℕ, k ∈ slots C N → x ∈ coreSet C N ∧ EchoCap.key N x = k := by
    by_cases hk : k ∈ slots C N
    · obtain ⟨x,hx,he⟩ := mem_image.mp hk
      exact ⟨x,fun _ => ⟨hx,he⟩⟩
    exact ⟨0,fun h => (hk h).elim⟩
  choose f hf using hs
  let B := (slots C N).image f
  have hd (x : ℕ) (hx : x ∈ B) : deep C N x := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    exact member.mp (hf k hk).1
  refine ⟨B,hd,⟨fun x hx => (hd x hx).1,?_⟩,?_⟩
  · intro x hx y hy he
    have hh := (key_same (mem_Ioo.mp (mem_filter.mp (hd x hx).1).1).2
      (mem_Ioo.mp (mem_filter.mp (hd y hy).1).1).2).mpr (Or.inr he)
    have ht := (hd x hx).2.1
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have hij := (hf i hi).2.symm.trans (hh.trans (hf j hj).2)
    exact ht (by rwa [← hij] at he)
  exact card_image_of_injOn fun i hi j hj he =>
    (hf i hi).2.symm.trans ((congrArg (EchoCap.key N) he).trans (hf j hj).2)

end
end AnchorCount
