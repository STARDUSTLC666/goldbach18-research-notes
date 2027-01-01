import GoldbachShiftAnchor

/-!
# Polynomially many successful displacement pairs per starting cell
-/

namespace ShiftCount
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open ShiftCode ShiftReserve ShiftSlice ShiftPair ShiftLinks ShiftAnchor RootLengths FanBudget FanScreen TileSupply MaskCapacity ShiftAxis ShiftDecay ShiftPlenty

def lacks (C : ℝ) (N k p q : ℕ) (S D : Finset ℕ) (tag : ℕ → ℕ) (x : ℕ) :=
  ((copies C N k p q S D tag x).card:ℝ) * (p*q:ℝ) < base N ^ 2

variable {C : ℝ} {N k p q x : ℕ} {D U S A : Finset ℕ} {tag : ℕ → ℕ}

theorem many (hd : ∀ d ∈ D, d < N) (hx : x < N) (hp : ShiftPlenty.rich N p D x)
    (hq : ShiftPlenty.rich N q D x) (hl : (q:ℝ) ≤ base N) (hb : 0 < base N)
    (h : lacks C N k p q S D tag x) :
    base N^2 ≤ (((menu N p q).filter (miss C N k S D tag x)).card:ℝ) * (p*q:ℝ) := by
  let X := (moves N p).filter (usable N D x)
  let Y := (moves N q).filter (usable N D x)
  let Z := (menu N p q).filter (miss C N k S D tag x)
  let H := copies C N k p q S D tag x
  have hu : X ×ˢ Y ⊆ (Z ∪ H) ∪ (X.image fun a => (a,a)) := by
    rintro ⟨u,v⟩ he
    obtain ⟨hx',hy'⟩ := mem_product.mp he
    by_cases ht : u = v
    · exact mem_union_right _ (mem_image.mpr ⟨u,hx',by rw [ht]⟩)
    obtain ⟨hu,ha⟩ := mem_filter.mp hx'
    obtain ⟨hv,hb'⟩ := mem_filter.mp hy'
    have hm : (u,v) ∈ menu N p q := mem_product.mpr ⟨hu,hv⟩
    by_cases hh : through C N k S D tag (u,v) x
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hm,hh⟩))
    exact mem_union_left _ (mem_union_left _
      (mem_filter.mpr ⟨hm,⟨ht,ha,hb'⟩,hh⟩))
  have hc := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hu).trans
    ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) card_image_le)))
  rw [card_product,Nat.cast_mul,Nat.cast_add,Nat.cast_add] at hc
  have h₁ : 2*base N ≤ (X.card:ℝ)*p :=
    (le_of_lt hp).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (choices hd hx p)) (Nat.cast_nonneg _))
  have h₂ : 2*base N ≤ (Y.card:ℝ)*q :=
    (le_of_lt hq).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (choices hd hx q)) (Nat.cast_nonneg _))
  have h₃ : base N ≤ (Y.card:ℝ)*q-q := by linarith only [h₂,hl]
  change (H.card:ℝ) * (p*q:ℝ) < base N^2 at h
  change base N^2 ≤ (Z.card:ℝ) * (p*q:ℝ)
  linarith only [h,mul_le_mul h₁ h₃ hb.le (by positivity),
    mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (p*q:ℝ))]

theorem few (hg : ShiftGeometry.ready C N) (hk : abundant C N k)
    (hp : p ≤ N) (hq : q ≤ N) (hb : 0 < base N)
    (hs : S ⊆ catalog C N) (hu : U ⊆ S) (ha : U ⊆ A) (ht : palette N tag A)
    (he : ∀ x ∈ U, base N^2 ≤
      (((menu N p q).filter (miss C N k S D tag x)).card:ℝ) * (p*q:ℝ)) :
    (U.card:ℝ) ≤ 9*base N := by
  have hh := sum_le_sum he
  rw [sum_const,nsmul_eq_mul,← sum_mul] at hh
  have hm : 0 ≤ mass N := by
    have := ShiftSlice.nonneg hg.1.1
    unfold mass
    positivity
  apply le_of_mul_le_mul_right _ (by positivity : 0 < base N^2)
  refine hh.trans ((mul_le_mul_of_nonneg_right (ShiftAnchor.count hg hk hs hu ha ht D p q)
    (by positivity : 0 ≤ (p*q:ℝ))).trans ?_)
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right (menu_size hp hq) hm).trans_eq ?_
  rw [mass,eq_base]
  ring

end
end ShiftCount
