import GoldbachShiftLocal

/-!
# Common translates on whole internally supported families of grids
-/

namespace ShiftCohort
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open ShiftIndependent ShiftAxis ShiftDecay ShiftLinks ShiftCode ShiftAnchor ShiftSlice FanBudget FanScreen TileBlock TilePartition TileSupply TileSize RootLengths RootPacking MaskCapacity ShiftPeel ShiftGeometry ShiftLocal

def works (C : ℝ) (N k : ℕ) (S D : Finset ℕ) (tag : ℕ → ℕ) (z : Move)
    (x : ℕ) (R : Finset ℕ) :=
  ∃ U ⊆ S, (∀ a ∈ U, compatible N D a z) ∧
    ∃ V ⊆ R, x ∈ V ∧ V ⊆ inner U k ∧ firm C N k tag V

def options (C : ℝ) (N k p q : ℕ) (S D : Finset ℕ) (tag : ℕ → ℕ) (x : ℕ) (R : Finset ℕ) :=
  (menu N p q).filter fun z => works C N k S D tag z x R

def shortfall (C : ℝ) (N k p q : ℕ) (S D : Finset ℕ) (tag : ℕ → ℕ) (x : ℕ) (R : Finset ℕ) :=
  ((options C N k p q S D tag x R).card:ℝ) * (p*q:ℝ) < base N ^ 2

def missing (C : ℝ) (N k : ℕ) (S D : Finset ℕ) (tag : ℕ → ℕ) (H : Tails) (x : ℕ) (z : Move) :=
  compatible N D x z ∧ ¬works C N k S D tag z x (H x)

def enough (C : ℝ) (N k : ℕ) :=
  abundant C N k ∧ spare C N k ∧
    log N^2 * log (log N) * ShiftGeometry.cost N + 2*dust N ≤ mass N

variable {C : ℝ} {N k p q x : ℕ} {S D U R A : Finset ℕ} {tag : ℕ → ℕ} {H : Tails}

theorem original (z : Move) (h : works C N k S D tag z x R) :
    through C N k S D tag z x := by
  obtain ⟨W,hw,ha,V,_,hv,hs,hf⟩ := h
  obtain ⟨b,hb,hc,hx⟩ := (hf _ hv).2.2
  have hi : V ⊆ W := hs.trans (filter_subset _ _)
  refine ⟨b,hb.mono (hi.trans hw),hc,hx,?_⟩
  intro a he
  exact ⟨ha _ (hi (hb.2.2.2 he)),ShiftLinks.lift (hs (hb.2.2.2 he)) hw
    (Subset.refl _) (Subset.refl _) (fun _ hy => (ha _ hy).2)⟩

theorem failed (hg : ready C N) (hk : enough C N k)
    (hs : S ⊆ catalog C N) (hu : U ⊆ S) (ha : U ⊆ A)
    (ht : palette N tag A) (ho : ordered H U) (D : Finset ℕ) (z : Move) :
    ((U.filter fun x => missing C N k S D tag H x z).card:ℝ) ≤ mass N := by
  let W := U.filter fun x => missing C N k S D tag H x z
  have hw : W ⊆ U := filter_subset _ _
  by_contra! h
  have he : W ⊆ catalog C N := hw.trans (hu.trans hs)
  have hi : inner W k ⊆ W := filter_subset _ _
  have hb : ((W \ inner W k).card:ℝ) + (inner W k).card = W.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hi
  have hx : log N^2 * log (log N) * ShiftGeometry.cost N + dust N < ((inner W k).card:ℝ) := by
    change mass N < (W.card:ℝ) at h
    linarith only [h,hb,hk.1.1 W he,hk.2.2]
  obtain ⟨V,hv,hn,hf⟩ := extract hg hk.2.1 (hi.trans (hw.trans ha)) (hi.trans he) ht hx
  obtain ⟨x,hx',hr⟩ := ho V (hv.trans (hi.trans hw)) hn
  exact (mem_filter.mp (hi (hv hx'))).2.2
    ⟨W,hw.trans hu,fun _ hy => (mem_filter.mp hy).2.1,V,hr,hx',hv,hf⟩

theorem count (hg : ready C N) (hk : enough C N k)
    (hs : S ⊆ catalog C N) (hu : U ⊆ S) (ha : U ⊆ A)
    (ht : palette N tag A) (ho : ordered H U) (D : Finset ℕ) (p q : ℕ) :
    ∑ x ∈ U, (((menu N p q).filter (missing C N k S D tag H x)).card:ℝ) ≤
      (menu N p q).card * mass N := by
  have he : ∑ x ∈ U, (((menu N p q).filter (missing C N k S D tag H x)).card:ℝ) =
      ∑ z ∈ menu N p q, ((U.filter fun x => missing C N k S D tag H x z).card:ℝ) := by
    simp only [card_filter,Nat.cast_sum]
    rw [sum_comm]
  rw [he]
  exact (sum_le_sum (fun z _ => failed hg hk hs hu ha ht ho D z)).trans_eq
    (by rw [sum_const,nsmul_eq_mul])

end
end ShiftCohort
