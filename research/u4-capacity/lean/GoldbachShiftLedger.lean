import GoldbachShiftCohort

/-!
# Count every loss over the entire deletion order once per modulus pair
-/

namespace ShiftLedger
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open ShiftIndependent ShiftAxis ShiftDecay ShiftLinks ShiftCode ShiftAnchor ShiftSlice FanBudget FanScreen TileBlock TilePartition TileSupply TileSize RootLengths RootPacking MaskCapacity ShiftPeel ShiftGeometry ShiftLocal ShiftCohort ShiftReserve
variable {C : ℝ} {N k p q x : ℕ} {D U S A : Finset ℕ} {tag : ℕ → ℕ} {H : Tails}

theorem many (hd : ∀ d ∈ D, d < N) (hx : x < N) (hp : ShiftPlenty.rich N p D x)
    (hq : ShiftPlenty.rich N q D x) (hl : (q:ℝ) ≤ base N) (hb : 0 < base N)
    (h : shortfall C N k p q S D tag x (H x)) :
    base N^2 ≤ (((menu N p q).filter (missing C N k S D tag H x)).card:ℝ) * (p*q:ℝ) := by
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
  have h₁ : 2*base N ≤ (X.card:ℝ)*p :=
    (le_of_lt hp).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (choices hd hx p)) (Nat.cast_nonneg _))
  have h₂ : 2*base N ≤ (Y.card:ℝ)*q :=
    (le_of_lt hq).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (choices hd hx q)) (Nat.cast_nonneg _))
  have h₃ : base N ≤ (Y.card:ℝ)*q-q := by linarith only [h₂,hl]
  change (OK.card:ℝ) * (p*q:ℝ) < base N^2 at h
  change base N^2 ≤ (Z.card:ℝ) * (p*q:ℝ)
  linarith only [h,mul_le_mul h₁ h₃ hb.le (by positivity),
    mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (p*q:ℝ))]

theorem few (hg : ShiftGeometry.ready C N) (hk : enough C N k)
    (hp : p ≤ N) (hq : q ≤ N) (hb : 0 < base N)
    (hs : S ⊆ catalog C N) (hu : U ⊆ S) (ha : U ⊆ A) (ht : palette N tag A)
    (ho : ordered H U) (he : ∀ x ∈ U, base N^2 ≤
      (((menu N p q).filter (missing C N k S D tag H x)).card:ℝ) * (p*q:ℝ)) :
    (U.card:ℝ) ≤ 9*base N := by
  have hh := sum_le_sum he
  rw [sum_const,nsmul_eq_mul,← sum_mul] at hh
  have hm : 0 ≤ mass N := by
    have := ShiftSlice.nonneg hg.1.1
    unfold mass
    positivity
  apply le_of_mul_le_mul_right _ (by positivity : 0 < base N^2)
  refine hh.trans ((mul_le_mul_of_nonneg_right (ShiftCohort.count hg hk hs hu ha ht ho D p q)
    (by positivity : 0 ≤ (p*q:ℝ))).trans ?_)
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right (menu_size hp hq) hm).trans_eq ?_
  rw [mass,eq_base]
  ring

theorem single (hg : ShiftGeometry.ready C N) (hk : enough C N k) (hn : 0 < N)
    (ht : error N ≤ base N ∧ 2*sqrt N ≤ base N)
    (hs : Shape N D A) {P : TileCommon.Family} (hr : packed C N D A P)
    (hS : S ⊆ catalog C N) (hu : U ⊆ S) (ha : U ⊆ A)
    (hm : palette N tag A) (ho : ordered H U) (hp : p ∈ moduli N) (hq : q ∈ moduli N) :
    ((U.filter (fun x => shortfall C N k p q S D tag x (H x))).card:ℝ) ≤ 15 * base N := by
  by_contra! h
  obtain ⟨hp',hp''⟩ := RootLengths.valid hp
  obtain ⟨hq',hq''⟩ := RootLengths.valid hq
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hL : sqrt N ≤ (N:ℝ) := sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have hpos : (0:ℝ) < N := by linarith only [hN]
  have hB : 0 < base N := lt_of_lt_of_le (by positivity) ht.2
  have hf : U.filter (fun x => shortfall C N k p q S D tag x (H x)) ⊆ A := (filter_subset _ _).trans ha
  obtain ⟨V,hv,hh,hx⟩ := ShiftPlenty.joint hp' hq' ht.1 (start hs hr hp hf) (start hs hr hq hf) h
  have hV : V ⊆ U := hv.trans (filter_subset _ _)
  apply hh.not_ge
  refine ShiftLedger.few (D:=D) hg hk (Nat.cast_le.mp (hp''.trans hL))
    (Nat.cast_le.mp (hq''.trans hL)) hB hS (hV.trans hu) (hV.trans ha) hm (H:=H) (fun Y hy => ho Y (hy.trans hV)) ?_
  intro x h
  exact ShiftLedger.many (H:=H) (fun d hd => (hs.1 d hd).2) (hs.2.1 x (ha (hV h))).2.1
    (hx x h).1 (hx x h).2 (by linarith only [hq'',ht.2,Nat.cast_nonneg (α:=ℝ) q])
    hB (mem_filter.mp (hv h)).2

end
end ShiftLedger
