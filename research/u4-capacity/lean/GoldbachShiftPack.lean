import GoldbachShiftPair

/-!
# Greedy packing preserves both copies and both residue budgets
-/

namespace ShiftPack
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open ShiftCode ShiftReserve ShiftSlice ShiftGeometry ShiftPair RootPacking RootLengths FanBudget TileBlock TilePartition TileSupply TileSize MaskCapacity

theorem cover_two {C : ℝ} {N p q : ℕ} {A : Finset ℕ} {tag : ℕ → ℕ}
    (hg : ready C N) (hn : 0 < N) (ht : error N ≤ base N ∧ 2*sqrt N ≤ base N)
    (hp : p ∈ moduli N) (hq : q ∈ moduli N)
    (hl : ∀ x ∈ A, x < N) (hm : palette N tag A)
    (U : Finset ℕ) (ha : U ⊆ A) (hu : U ⊆ catalog C N)
    (D E : Finset ℕ) (hr : room N p U D) (hs : room N q U E)
    (hd : ∀ d ∈ D, d < N) (he : ∀ e ∈ E, e < N) :
    ∃ T f g, twinned C N p q U D E tag f g T ∧
      ((U \ cover T).card:ℝ) ≤ 15 * base N := by
  induction U using Finset.strongInductionOn generalizing D E with
  | _ U ih =>
    by_cases h : (U.card:ℝ) ≤ 15 * base N
    · exact ⟨∅,id,id,by simp [twinned,Tiling,carries,cover],by simpa [cover]⟩
    obtain ⟨b,hb,hc,f,g,hf,hg',hh⟩ := pick hg hn ht hp hq hr hs hd he ha hu
      (fun x hx => hl x (ha hx)) hm (lt_of_not_ge h)
    have hn' := hb.occupied hg.1.2.2.1 hg.1.2.2.2.1
    obtain ⟨T,f',g',hT,hk⟩ := ih (U \ cells b) (sdiff_ssubset hb.2.2.2 hn')
      (sdiff_subset.trans ha) (sdiff_subset.trans hu) (D \ (cells b).image f) (E \ (cells b).image g)
      (ShiftReserve.remove hr hb.2.2.2 hf) (ShiftReserve.remove hs hb.2.2.2 hg')
      (fun x hx => hd x (mem_sdiff.mp hx).1) (fun x hx => he x (mem_sdiff.mp hx).1)
    refine ⟨insert b T,_,_,ShiftPair.add hb hc hf hg' hh hT,?_⟩
    have hc' : U \ cover (insert b T) = (U \ cells b) \ cover T := by
      ext
      simp [cover]
      tauto
    rwa [hc']

theorem mono {C : ℝ} {N p q : ℕ} {U V D E : Finset ℕ} {f g tag : ℕ → ℕ}
    {R T : Finset Table} (ht : twinned C N p q U D E tag f g T)
    (hu : U ⊆ V) (hr : R ⊆ T) :
    twinned C N p q V D E tag f g R := by
  have hs : cover R ⊆ cover T := biUnion_subset_biUnion_of_subset_left cells hr
  have hf (i : ℕ) (B : Finset ℕ) (j : ℕ → ℕ) (h : carries i (cover T) B j) :
      carries i (cover R) B j :=
    ⟨h.1.mono (fun _ h => hs h),fun x hx => h.2 x (hs hx)⟩
  exact ⟨⟨fun _ h _ h' => ht.1.1 (hr h) (hr h'),fun b hb => (ht.1.mono hu).2 b (hr hb)⟩,
    hf _ _ _ ht.2.1,hf _ _ _ ht.2.2.1,fun b hb => ht.2.2.2 b (hr hb)⟩

end
end ShiftPack
