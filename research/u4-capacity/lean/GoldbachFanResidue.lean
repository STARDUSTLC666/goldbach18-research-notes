import GoldbachFanSharp

/-!
# Counting cells in any chosen family of residue classes using the full tests
-/

namespace FanResidue
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanMeter RootPacking RootLengths TileCommon

def selected (f : ℕ → ℕ) (Z U : Finset ℕ) := U.filter fun x => f x ∈ Z
def scarce (δ : ℝ) (f : ℕ → ℕ) (M D : Finset ℕ) :=
  (M.image f).filter fun p => degree f D p ≤ δ * degree f M p

theorem price {δ : ℝ} (hδ : 0 ≤ δ) (f : ℕ → ℕ) (M D : Finset ℕ) :
    ((selected f (scarce δ f M D) D).card:ℝ) ≤ δ*M.card := by
  let Z := scarce δ f M D
  rw [selected,← FanMeter.count]
  refine (sum_le_sum (s:=Z) (fun p hp => (mem_filter.mp hp).2 :
    ∀ p ∈ Z, degree f D p ≤ δ * degree f M p)).trans ?_
  rw [← mul_sum,FanMeter.count]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_filter_le _ _)) hδ

theorem single {C : ℝ} {N q : ℕ} {D A : Finset ℕ} {P : Family}
    (hs : Shape N D A) (hp : packed C N D A P) (hq : q ∈ moduli N)
    (f : ℕ → ℕ) (hf : ∀ e ∈ P q, f e.1 = f e.2) (Z : Finset ℕ) :
    ((selected f Z A).card:ℝ) ≤ (selected f Z D).card + error N := by
  let E := (P q).filter fun e => f e.2 ∈ Z
  have hu : selected f Z A ⊆ E.image Prod.snd ∪ (A \ hits P q) := by
    intro a ha
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    by_cases h : a ∈ hits P q
    · obtain ⟨e,hh,rfl⟩ := mem_image.mp h
      exact mem_union_left _ (mem_image.mpr ⟨e,mem_filter.mpr ⟨hh,he⟩,rfl⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨ha,h⟩)
  have hm := (hp.2 q hq).1
  have hi : E.card ≤ (selected f Z D).card := by
    apply card_le_card_of_injOn Prod.fst _ (hm.1.mono (fun _ he => (mem_filter.mp he).1))
    intro e he
    obtain ⟨he',hh⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(hm.2.2 e he').1,(hf e he').symm ▸ hh⟩
  have hw := (card_le_card hu).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans hi) le_rfl))
  have hx := Nat.cast_le (α:=ℝ) |>.mpr hw
  rw [Nat.cast_add] at hx
  exact hx.trans (add_le_add le_rfl (TileCommon.single hs hp hq))

end
end FanResidue
