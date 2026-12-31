import GoldbachMaskCells

/-!
# Selecting the same residue table on the two sides of the original swap
-/

namespace MaskJoint
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open MaskCells MaskCompare MaskFull PeelCore PeelRows PeelUniform PairedAsymptotic
  SparseFamily BranchPacking SparseBalanced

def common (C : ℝ) (N : ℕ) (D A V : Finset ℕ) (f : Round → ℕ → ℕ)
    (B : ℝ) (U : Finset ℕ) (J : Marks) : Prop :=
  cost N J < 4*log (log N) ∧ inside C N V U ∧ filled N B U J ∧
  PeelStable.stable N B U ∧ MaskCells.valid C N D A U J ∧ supported C N U A f ∧
  close N (keep N D J) (keep N A J) ∧ shared C N D A U J

def allowance (N : ℕ) (B : ℝ) := 31*scale N + 5*log (log N)*B

theorem select {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ V f, layer C N D A V f → ∀ S ⊆ D, ∀ B : ℝ, 0 ≤ B → allowance N B < S.card →
    ∃ U ⊆ S, ∃ J, common C N D A V f B U J ∧
      (S.card:ℝ) ≤ U.card + allowance N B := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [PeelTail.size hc,SparseBalanced.small hc,PeelUniform.uniform hc,
    MaskFull.extract,MaskCompare.moves hc,ProfileSquares.asymptotics,ClassParameters.levels,
    hg.eventually (eventually_ge_atTop 44)] with N hx hw hu hp hm h hv' hl
  intro D A hs ht V f hv S hS B hb hlarge
  let E := PeelTail.exceptional C N A ∪ blockedSet C N A
  let R := (S ∩ V) \ E
  have hi : R ⊆ S ∩ V := sdiff_subset
  have hr := hi.trans inter_subset_left
  have hr' := hi.trans inter_subset_right
  have hn : R ⊆ range N := fun n hn => mem_range.mpr (hs.1 n (hS (hr hn))).2
  have hsub : S ⊆ (R ∪ E) ∪ (D \ V) := by
    intro n hn
    by_cases h' : n ∈ V
    · refine mem_union_left _ ?_
      by_cases he : n ∈ E
      · exact mem_union_right _ he
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hn,h'⟩,he⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hS hn,h'⟩)
  have he : (E.card:ℝ) ≤ 2*unitError N := by
    rw [two_mul]
    refine le_trans ?_ (add_le_add (hx D A hs ht) (hw D A hs ht))
    exact_mod_cast card_union_le (PeelTail.exceptional C N A) (blockedSet C N A)
  have ha : (S.card:ℝ) ≤ (R.card:ℝ) + E.card + ((D \ V).card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le R E) le_rfl))
  have hcost : (S.card:ℝ) ≤ R.card + 28*scale N := by
    linarith only [ha,he,hv.2.1,ClassInterval.unit_le h.2.1 h.2.2.1]
  have hbig : 5*log (log N)*B + 3*SliceTail.err N < R.card := by
    unfold allowance at hlarge
    linarith only [hlarge,hcost,SliceTail.err_le h.2.1 h.2.2.1]
  obtain ⟨J,hj,hk,h₁⟩ := hp R hn B hb hbig
  let U := keep N R J
  have hU : U ⊆ R := filter_subset _ _
  have hV := hU.trans hr'
  have hD := (hU.trans hr).trans hS
  have hvU : MaskCells.valid C N D A U J := by
    refine ⟨filter_subset_filter _ (hr.trans hS),fun n h => ?_⟩
    exact fun hx => (mem_sdiff.mp (hU h)).2 (mem_union_right _ hx)
  have h₀ := h.2.2.1
  have ht' := hm D A hs ht J (by linarith only [hj,h₀])
  refine ⟨U,hU.trans hr,J,⟨hj,⟨hV,hu D A hs ht U (Or.inl hD)
    (fun _ hn he => (mem_sdiff.mp (hU hn)).2 (mem_union_left _ he)),
      fun _ hn => hv.2.2.1 _ (hV hn)⟩,hk,stable_of hk,hvU,
        cells (positives h₀).1 hv.2.2 hV,ht',
        dense hs hl h₀ (BranchTable.size hv'.1 hv'.2.1) ht' hvU⟩,?_⟩
  unfold allowance U
  linarith only [hcost,h₁,MarkedUniform.scale_nonneg N]

end
end MaskJoint
