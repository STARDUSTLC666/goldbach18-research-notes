import GoldbachShiftLinks

/-!
# Pack all but the same error while retaining square partners for every cell
-/

namespace ShiftStrong
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open ShiftCode ShiftReserve ShiftSlice ShiftGeometry ShiftPair ShiftLinks RootPacking RootLengths FanBudget TileBlock TilePartition TileSupply TileSize MaskCapacity ShiftAxis ShiftDecay

theorem pack {C : ℝ} {N k p q : ℕ} {A F : Finset ℕ} {tag : ℕ → ℕ}
    (hg : ready C N) (hn : 0 < N) (ht : error N ≤ base N ∧ 2*sqrt N ≤ base N)
    (hp : p ∈ moduli N) (hq : q ∈ moduli N) (hK : abundant C N k)
    (hl : ∀ x ∈ A, x < N) (hm : palette N tag A) (hf : ∀ x ∈ F, x < N)
    (U : Finset ℕ) (ha : U ⊆ A) (hu : U ⊆ catalog C N)
    (D E : Finset ℕ) (hr : room N p U D) (hs : room N q U E)
    (hd : D ⊆ F) (he : E ⊆ F) :
    ∃ T f g, twinned C N p q U D E tag f g T ∧
      (∀ x ∈ cover T, links k A F x (f x) (g x)) ∧
      ((U \ cover T).card:ℝ) ≤ 15 * base N := by
  induction U using Finset.strongInductionOn generalizing D E with
  | _ U ih =>
    by_cases h : (U.card:ℝ) ≤ 15 * base N
    · exact ⟨∅,id,id,by simp [twinned,Tiling,carries,cover],by simp [cover],by simpa [cover]⟩
    obtain ⟨u,h₁,v,h₂,h₃,W,hw,h₄,h₅⟩ := two hp hq hn ht hr hs
      (fun _ hx => hf _ (hd hx)) (fun _ hx => hf _ (he hx)) (fun _ hx => hl _ (ha hx))
      (lt_of_not_ge h)
    obtain ⟨b,hi,hc⟩ := ShiftLinks.find hg hK (hw.trans ha) (hw.trans hu) hm h₄
    have hh : cells b ⊆ W := hi.2.2.2.trans (filter_subset _ _)
    have hb := hi.mono ((show inner W k ⊆ W from filter_subset _ _).trans hw)
    have hA := holds (B:=cells b) (fun x hx => (h₅ x (hh hx)).1) h₁
    have hB := holds (B:=cells b) (fun x hx => (h₅ x (hh hx)).2) h₂
    have hP : pattern N p q (step N u) (step N v) b :=
      ⟨u,h₁,v,h₂,h₃,fun x hx => ⟨Nat.sub_add_cancel (h₅ x (hh hx)).1.1,
        Nat.sub_add_cancel (h₅ x (hh hx)).2.1⟩⟩
    have hn' := hb.occupied hg.1.2.2.1 hg.1.2.2.2.1
    obtain ⟨T,f',g',hT,hg',hk⟩ := ih (U \ cells b) (sdiff_ssubset hb.2.2.2 hn')
      (sdiff_subset.trans ha) (sdiff_subset.trans hu) (D \ (cells b).image (step N u))
      (E \ (cells b).image (step N v))
      (ShiftReserve.remove hr hb.2.2.2 hA) (ShiftReserve.remove hs hb.2.2.2 hB)
      (sdiff_subset.trans hd) (sdiff_subset.trans he)
    refine ⟨insert b T,_,_,ShiftPair.add hb hc hA hB hP hT,?_,?_⟩
    · intro x hx
      rw [show cover (insert b T) = cells b ∪ cover T from biUnion_insert] at hx
      by_cases hxb : x ∈ cells b
      · simp only [glue,ite_eq_left hxb]
        exact ShiftLinks.lift (hi.2.2.2 hxb) (hw.trans ha) hd he h₅
      simp only [glue,ite_eq_right hxb]
      exact hg' x ((mem_union.mp hx).resolve_left hxb)
    · have hc' : U \ cover (insert b T) = (U \ cells b) \ cover T := by
        ext
        simp [cover]
        tauto
      rwa [hc']

end
end ShiftStrong
