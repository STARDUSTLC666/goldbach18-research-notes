import GoldbachProductMove

/-!
# Two tables chosen on different sides, even at different pruning times
-/

namespace ProductPair
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open PeelLoop PeelLoss PeelRows ProductHits MaskCells PairedAsymptotic
open MarkedUniform (levelZ)

def left (C : ℝ) (N b i : ℕ) (S A : Finset ℕ) := (run N b i (start C N S A)).1
def right (C : ℝ) (N b i : ℕ) (S A : Finset ℕ) := (run N b i (start C N S A)).2

def toll (C : ℝ) (N b i j : ℕ) (S A : Finset ℕ) (J K : Marks) : ℝ :=
  ((hits N (left C N b i S A) J).card:ℝ) + (hits N (right C N b j S A) K).card

theorem toll_nn (C : ℝ) (N b i j : ℕ) (S A : Finset ℕ) (J K : Marks) :
    0 ≤ toll C N b i j S A J K := by unfold toll; positivity

theorem split (N : ℕ) (U : Finset ℕ) (J K : Marks) :
    (U.card:ℝ) ≤ (keep N U (J ∪ K)).card + ((hits N U J).card:ℝ) + ((hits N U K).card:ℝ) := by
  have hi : U ⊆ keep N U (J ∪ K) ∪ hits N U J ∪ hits N U K := by
    intro n hn
    by_cases h : n ∈ keep N U (J ∪ K)
    · exact mem_union_left _ (mem_union_left _ h)
    obtain ⟨_,p,hp,h⟩ := hits_iff.mp (Finset.mem_sdiff.mpr ⟨hn,h⟩ :
      n ∈ hits N U (J ∪ K))
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ (mem_union_right _ (hits_iff.mpr ⟨hn,p,hp,h⟩))
    exact mem_union_right _ (hits_iff.mpr ⟨hn,p,hp,h⟩)
  exact_mod_cast (card_le_card hi).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) le_rfl))

theorem survivors {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ S ⊆ D, ∀ b i j : ℕ, ∀ J K : Marks, ∃ T ⊆ S, FreeCoverage.rough (levelZ N) T ∧
      (∀ n ∈ T, ∀ p ∈ AvoidScale.primes N, (p,n % p) ∉ J ∪ K) ∧
      (S.card:ℝ) ≤ T.card + toll C N b i j S A J K + MaskStrong.bound C b * scale N +
        24 * SliceTail.err N := by
  filter_upwards [MaskStrong.main hc,BranchPacking.supply hc,AvoidScale.subset,
    ProductMove.move hc,ProfileSquares.asymptotics] with N hm hv hp hw h
  intro D A hs ht S hS b i j J K
  rcases le_or_gt (S.card:ℝ) (MaskStrong.bound C b * scale N) with hsmall|hbig
  · refine ⟨∅,empty_subset _,by simp [FreeCoverage.rough],by simp,?_⟩
    have he : 0 ≤ SliceTail.err N := by
      have := zero_lt_one.trans_le h.2.1
      unfold SliceTail.err
      positivity
    rw [card_empty,Nat.cast_zero]
    linarith only [hsmall,he,toll_nn C N b i j S A J K]
  obtain ⟨V,f,hv⟩ := hv D A hs ht
  obtain ⟨U,hU,B,hj,he⟩ := hm D A hs ht V f hv S hS b hbig
  have h₀ := shelter hp hj
  have h₁ : U ⊆ left C N b i S A :=
    (persists (Y:=start C N S A) hU (filter_subset _ _) h₀ i).1
  have h₂ : pool C N A B ⊆ right C N b j S A :=
    (persists (Y:=start C N S A) hU (filter_subset _ _) h₀ j).2
  obtain ⟨_,hi,_,_,ha,_⟩ := hj.1
  have h₃ := hw D A hs ht B K U ha.1 _ h₂
  have h₄ := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (mono (N:=N) h₁ J))
  refine ⟨keep N U (J ∪ K),(filter_subset _ _).trans hU,
    fun _ hn => hi.2.2 _ (mem_filter.mp hn).1,fun _ hn => (retained.mp hn).2,?_⟩
  unfold toll
  linarith only [he,h₃,h₄,split N U J K]

end
end ProductPair
