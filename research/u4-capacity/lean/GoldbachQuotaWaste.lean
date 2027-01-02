import GoldbachShiftBound

/-!
# Retain the actual geometric threshold in the count of failed displacements
-/

namespace QuotaWaste
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open ShiftCode ShiftAnchor ShiftPeel ShiftCohort ShiftCore ShiftAxis ShiftDecay ShiftGeometry ShiftLocal MaskCapacity FanBudget FanScreen RootLengths TileBlock TilePartition TileSupply TileSize TilePrimes

def waste (N : ℕ) := log N^2 * log (log N) * ShiftGeometry.cost N + 2*dust N

variable {C : ℝ} {N k p q x : ℕ} {S D U R A : Finset ℕ} {tag : ℕ → ℕ} {H : Tails}

theorem failed (hg : ready C N) (hk : enough C N k)
    (hs : S ⊆ catalog C N) (hu : U ⊆ S) (ha : U ⊆ A)
    (ht : palette N tag A) (ho : ordered H U) (D : Finset ℕ) (z : Move) :
    ((U.filter fun x => missing C N k S D tag H x z).card:ℝ) ≤ waste N := by
  let W := U.filter fun x => missing C N k S D tag H x z
  have hw : W ⊆ U := filter_subset _ _
  by_contra! h
  have he : W ⊆ catalog C N := hw.trans (hu.trans hs)
  have hi : inner W k ⊆ W := filter_subset _ _
  have hb : ((W \ inner W k).card:ℝ) + (inner W k).card = W.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hi
  have hx : log N^2 * log (log N) * ShiftGeometry.cost N + dust N < ((inner W k).card:ℝ) := by
    change waste N < (W.card:ℝ) at h
    unfold waste at h
    linarith only [h,hb,hk.1.1 W he]
  obtain ⟨V,hv,hn,hf⟩ := extract hg hk.2.1 (hi.trans (hw.trans ha)) (hi.trans he) ht hx
  obtain ⟨x,hx',hr⟩ := ho V (hv.trans (hi.trans hw)) hn
  exact (mem_filter.mp (hi (hv hx'))).2.2
    ⟨W,hw.trans hu,fun _ hy => (mem_filter.mp hy).2.1,V,hr,hx',hv,hf⟩

theorem count (hg : ready C N) (hk : enough C N k)
    (hs : S ⊆ catalog C N) (hu : U ⊆ S) (ha : U ⊆ A)
    (ht : palette N tag A) (ho : ordered H U) (D : Finset ℕ) (p q : ℕ) :
    ∑ x ∈ U, (((menu N p q).filter (missing C N k S D tag H x)).card:ℝ) ≤
      (menu N p q).card * waste N := by
  have he : ∑ x ∈ U, (((menu N p q).filter (missing C N k S D tag H x)).card:ℝ) =
      ∑ z ∈ menu N p q, ((U.filter fun x => missing C N k S D tag H x z).card:ℝ) := by
    simp only [card_filter,Nat.cast_sum]
    rw [sum_comm]
  rw [he]
  exact (sum_le_sum (fun z _ => failed hg hk hs hu ha ht ho D z)).trans_eq
    (by rw [sum_const,nsmul_eq_mul])

end
end QuotaWaste
