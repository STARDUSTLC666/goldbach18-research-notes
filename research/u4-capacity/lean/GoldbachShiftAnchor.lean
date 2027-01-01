import GoldbachShiftResult

/-!
# A failed displacement pair can be charged to very few starting cells
-/

namespace ShiftAnchor
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open ShiftCode ShiftReserve ShiftSlice ShiftPair ShiftLinks RootLengths FanBudget FanScreen TileBlock TilePartition TileSupply TileSize MaskCapacity ShiftAxis ShiftDecay

abbrev Move := ℕ × ℕ

def menu (N p q : ℕ) := moves N p ×ˢ moves N q

def compatible (N : ℕ) (D : Finset ℕ) (a : ℕ) (z : Move) :=
  z.1 ≠ z.2 ∧ usable N D a z.1 ∧ usable N D a z.2

def through (C : ℝ) (N k : ℕ) (S D : Finset ℕ) (tag : ℕ → ℕ) (z : Move) (x : ℕ) :=
  ∃ b, Grid (rows C N) (depth N) S b ∧ uniform tag b ∧ x ∈ cells b ∧
    ∀ a ∈ cells b, compatible N D a z ∧ links k S D a (step N z.1 a) (step N z.2 a)

def miss (C : ℝ) (N k : ℕ) (S D : Finset ℕ) (tag : ℕ → ℕ) (x : ℕ) (z : Move) :=
  compatible N D x z ∧ ¬through C N k S D tag z x

def copies (C : ℝ) (N k p q : ℕ) (S D : Finset ℕ) (tag : ℕ → ℕ) (x : ℕ) :=
  (menu N p q).filter fun z => through C N k S D tag z x

variable {C : ℝ} {N k p q : ℕ} {S D U A : Finset ℕ} {tag : ℕ → ℕ}

theorem failed (hg : ShiftGeometry.ready C N) (hk : abundant C N k)
    (hs : S ⊆ catalog C N) (hu : U ⊆ S) (ha : U ⊆ A)
    (ht : palette N tag A) (D : Finset ℕ) (z : Move) :
    ((U.filter fun x => miss C N k S D tag x z).card:ℝ) ≤ mass N := by
  let W := U.filter fun x => miss C N k S D tag x z
  have hw : W ⊆ U := filter_subset _ _
  by_contra! h
  obtain ⟨b,hb,hc⟩ := ShiftLinks.find hg hk (hw.trans ha) ((hw.trans hu).trans hs) ht h
  have hi : cells b ⊆ W := hb.2.2.2.trans (filter_subset _ _)
  have hj : W ⊆ S := hw.trans hu
  obtain ⟨x,hx⟩ := hb.occupied hg.1.2.2.1 hg.1.2.2.2.1
  refine (mem_filter.mp (hi hx)).2.2 ⟨b,hb.mono ((filter_subset _ _).trans hj),hc,hx,?_⟩
  intro a he
  exact ⟨(mem_filter.mp (hi he)).2.1,
    ShiftLinks.lift (hb.2.2.2 he) hj (Subset.refl _) (Subset.refl _)
      (fun _ hy => (mem_filter.mp hy).2.1.2)⟩

theorem count (hg : ShiftGeometry.ready C N) (hk : abundant C N k)
    (hs : S ⊆ catalog C N) (hu : U ⊆ S) (ha : U ⊆ A)
    (ht : palette N tag A) (D : Finset ℕ) (p q : ℕ) :
    ∑ x ∈ U, (((menu N p q).filter (miss C N k S D tag x)).card:ℝ) ≤
      (menu N p q).card * mass N := by
  have he : ∑ x ∈ U, (((menu N p q).filter (miss C N k S D tag x)).card:ℝ) =
      ∑ z ∈ menu N p q, ((U.filter fun x => miss C N k S D tag x z).card:ℝ) := by
    simp only [card_filter,Nat.cast_sum]
    rw [sum_comm]
  rw [he]
  exact (sum_le_sum (fun z _ => failed hg hk hs hu ha ht D z)).trans_eq
    (by rw [sum_const,nsmul_eq_mul])

theorem menu_size (hp : p ≤ N) (hq : q ≤ N) :
    ((menu N p q).card:ℝ) * (p*q:ℝ) ≤ 9*(N:ℝ)^2 := by
  have h := mul_le_mul (ShiftCode.size hp) (ShiftCode.size hq)
    (by positivity) (by positivity)
  rw [menu,card_product,Nat.cast_mul]
  linarith only [h]

end
end ShiftAnchor
