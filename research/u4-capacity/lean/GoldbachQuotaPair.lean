import GoldbachQuotaFlow
import GoldbachQuotaWaste

/-!
# Pointwise bound with a separate diagonal and geometric correction
-/

namespace QuotaPair
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open ShiftCode ShiftAnchor ShiftPeel ShiftCohort ShiftCore ShiftAxis ShiftDecay ShiftGeometry ShiftLocal MaskCapacity FanBudget FanScreen RootLengths TileBlock TilePartition TileSupply TileSize TilePrimes QuotaWaste QuotaFlow

def countBad (C : ℝ) (N k : ℕ) (S D : Finset ℕ) (tag : ℕ → ℕ) (H : Tails)
    (i : Move) (x : ℕ) : ℝ :=
  ((menu N i.1 i.2).filter (missing C N k S D tag H x)).card

def extra (C : ℝ) (N k : ℕ) (S D : Finset ℕ) (tag : ℕ → ℕ) (H : Tails)
    (i : Move) (x : ℕ) : ℝ :=
  (countBad C N k S D tag H i x * (i.1*i.2:ℝ) + 3*N*sqrt N) / (2 * base N^2)

variable {C : ℝ} {N k p q x : ℕ} {D S : Finset ℕ} {tag : ℕ → ℕ} {H : Tails}

theorem raw (hd : ∀ d ∈ D, d < N) (hx : x < N) (hp : p ≤ N) (hq : (q:ℝ) ≤ sqrt N)
    (h : shortfall C N k p q S D tag x (H x)) :
    sizeAt p D x * sizeAt q D x ≤ base N^2 +
      (countBad C N k S D tag H (p,q) x * (p*q:ℝ) + 3*N*sqrt N) := by
  let X := (moves N p).filter (usable N D x)
  let Y := (moves N q).filter (usable N D x)
  let Z := (menu N p q).filter (missing C N k S D tag H x)
  let OK := options C N k p q S D tag x (H x)
  have hu : X ×ˢ Y ⊆ (Z ∪ OK) ∪ (X.image fun a => (a,a)) := by
    rintro ⟨u,v⟩ he
    obtain ⟨hx',hy'⟩ := mem_product.mp he
    by_cases ht : u = v
    · exact mem_union_right _ (mem_image.mpr ⟨u,hx',by rw [ht]⟩)
    obtain ⟨hu,ha⟩ := mem_filter.mp hx'
    obtain ⟨hv,hb'⟩ := mem_filter.mp hy'
    have hm : (u,v) ∈ menu N p q := mem_product.mpr ⟨hu,hv⟩
    by_cases hh : works C N k S D tag (u,v) x (H x)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hm,hh⟩))
    exact mem_union_left _ (mem_union_left _
      (mem_filter.mpr ⟨hm,⟨ht,ha,hb'⟩,hh⟩))
  have hc := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hu).trans
    ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) card_image_le)))
  rw [card_product,Nat.cast_mul,Nat.cast_add,Nat.cast_add] at hc
  have h₁ : sizeAt p D x ≤ (X.card:ℝ)*p :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (choices hd hx p)) (Nat.cast_nonneg _)
  have h₂ : sizeAt q D x ≤ (Y.card:ℝ)*q :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (choices hd hx q)) (Nat.cast_nonneg _)
  have h₃ : (X.card:ℝ)*p ≤ 3*N :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _))
      (Nat.cast_nonneg _)).trans (ShiftCode.size hp)
  change (OK.card:ℝ) * (p*q:ℝ) < base N^2 at h
  change sizeAt p D x * sizeAt q D x ≤ base N^2 + ((Z.card:ℝ)*(p*q:ℝ) + 3*N*sqrt N)
  refine (mul_le_mul h₁ h₂ (by unfold sizeAt;positivity) (by positivity)).trans ?_
  linarith only [h,mul_le_mul h₃ hq (by positivity) (by positivity),
    mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (p*q:ℝ))]

theorem pointwise (hd : ∀ d ∈ D, d < N) (hx : x < N) (hp : p ≤ N)
    (hq : (q:ℝ) ≤ sqrt N) (hb : 0 < base N) :
    (if shortfall C N k p q S D tag x (H x) then (1:ℝ) else 0) ≤
      pair N D (p,q) x + extra C N k S D tag H (p,q) x := by
  have he : 0 ≤ countBad C N k S D tag H (p,q) x * (p*q:ℝ) + 3*N*sqrt N := by
    unfold countBad
    positivity
  split
  · rename_i h
    exact QuotaPrice.charge hb he (raw hd hx hp hq h)
  exact add_nonneg (add_nonneg (QuotaPrice.range_price hb.le _).1
    (QuotaPrice.range_price hb.le _).1) (div_nonneg he (by positivity))

end
end QuotaPair
