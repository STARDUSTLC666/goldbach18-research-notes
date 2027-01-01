import GoldbachShiftCount

/-!
# A simultaneous upper bound in terms of the surviving starting cells
-/

namespace ShiftScreen
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open ShiftCode ShiftReserve ShiftLinks ShiftAnchor ShiftCount RootLengths FanBudget FanScreen TileSupply MaskCapacity ShiftAxis ShiftDecay RootPacking

variable {C : ℝ} {N k p q : ℕ} {D S A U : Finset ℕ} {tag : ℕ → ℕ}

theorem single (hg : ShiftGeometry.ready C N) (hk : abundant C N k) (hn : 0 < N)
    (ht : error N ≤ base N ∧ 2*sqrt N ≤ base N)
    (hs : Shape N D A) {P : TileCommon.Family} (hr : packed C N D A P)
    (hS : S ⊆ catalog C N) (hu : U ⊆ S) (ha : U ⊆ A)
    (hm : palette N tag A) (hp : p ∈ moduli N) (hq : q ∈ moduli N) :
    ((U.filter (lacks C N k p q S D tag)).card:ℝ) ≤ 15 * base N := by
  by_contra! h
  obtain ⟨hp',hp''⟩ := RootLengths.valid hp
  obtain ⟨hq',hq''⟩ := RootLengths.valid hq
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hL : sqrt N ≤ (N:ℝ) := sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have hpos : (0:ℝ) < N := by linarith only [hN]
  have hB : 0 < base N := lt_of_lt_of_le (by positivity) ht.2
  have hf : U.filter (lacks C N k p q S D tag) ⊆ A := (filter_subset _ _).trans ha
  obtain ⟨V,hv,hh,hx⟩ := ShiftPlenty.joint hp' hq' ht.1 (start hs hr hp hf) (start hs hr hq hf) h
  have hV : V ⊆ U := hv.trans (filter_subset _ _)
  apply hh.not_ge
  refine ShiftCount.few (D:=D) hg hk (Nat.cast_le.mp (hp''.trans hL))
    (Nat.cast_le.mp (hq''.trans hL)) hB hS (hV.trans hu) (hV.trans ha) hm ?_
  intro x h
  exact ShiftCount.many (fun d hd => (hs.1 d hd).2) (hs.2.1 x (ha (hV h))).2.1
    (hx x h).1 (hx x h).2 (by linarith only [hq'',ht.2,Nat.cast_nonneg (α:=ℝ) q])
    hB (mem_filter.mp (hv h)).2

def screen (C : ℝ) (N k : ℕ) (S D : Finset ℕ) (tag : ℕ → ℕ) (I : Finset Move) :=
  S \ I.biUnion fun z => S.filter (lacks C N k z.1 z.2 S D tag)

theorem combine {I : Finset Move} (h : ((A \ S).card:ℝ) ≤ 684*FanScreen.loss N)
    (hp : ∀ z ∈ I, (((A ∩ S).filter (lacks C N k z.1 z.2 S D tag)).card:ℝ) ≤ 15*base N) :
    (A.card:ℝ) ≤ (screen C N k S D tag I).card + (684*FanScreen.loss N + I.card*(15*base N)) := by
  let W := fun z : Move => (A ∩ S).filter (lacks C N k z.1 z.2 S D tag)
  have hu : A ⊆ screen C N k S D tag I ∪ ((A \ S) ∪ I.biUnion W) := by
    intro x hx
    by_cases hs : x ∈ S
    · by_cases ht : x ∈ I.biUnion fun z => S.filter (lacks C N k z.1 z.2 S D tag)
      · obtain ⟨z,hz,hw⟩ := mem_biUnion.mp ht
        exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr
          ⟨z,hz,mem_filter.mpr ⟨mem_inter.mpr ⟨hx,hs⟩,(mem_filter.mp hw).2⟩⟩))
      exact mem_union_left _ (mem_sdiff.mpr ⟨hs,ht⟩)
    exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨hx,hs⟩))
  have hi := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hu).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)))
  push_cast at hi
  refine hi.trans (add_le_add le_rfl (add_le_add h ?_))
  have hh := Nat.cast_le (α:=ℝ) |>.mpr (card_biUnion_le (s:=I) (t:=W))
  rw [Nat.cast_sum] at hh
  exact hh.trans ((sum_le_sum hp).trans_eq (by rw [sum_const,nsmul_eq_mul]))

end
end ShiftScreen
