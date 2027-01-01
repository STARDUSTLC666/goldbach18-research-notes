import GoldbachFanCommon

/-!
# A density-one conclusion from a variable bound on partner counts
-/

namespace FanDensity
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanScale FanPool FanSupply FanAvoid FanCommon

def failures (P : ℕ → Prop) (X : ℕ) := (Icc 1 X).filter fun N => ¬ P N

theorem cost {X : ℕ} {δ : ℝ} (hδ : 0 < δ) (hn : 0 < X) (hl : 1 ≤ log X)
    {I U : Finset ℕ} (hu : (U.card:ℝ) ≤ 4*X/log X)
    (hi : ∀ N ∈ I, (16/δ/δ)*(δ*J X) ≤ (FanAvoid.paired N U).card) :
    (I.card:ℝ) ≤ δ*X := by
  have hm := (sum_le_sum hi).trans (FanCommon.count I U)
  rw [sum_const,nsmul_eq_mul] at hm
  have hp : 0 < 16/δ/δ*(δ*J X) := by have := positive hn hl; positivity
  apply le_of_mul_le_mul_right _ hp
  refine (hm.trans (pow_le_pow_left₀ (by positivity) hu 2)).trans_eq ?_
  unfold J
  field_simp
  ring

theorem few {a : ℝ} (ha : 0 ≤ a) {P : ℕ → Prop}
    (h : ∀ M : ℝ, ∀ᶠ N : ℕ in atTop, ((hits a N).card:ℝ) ≤ M*J N → P N)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ((failures P X).card:ℝ) ≤ 2*δ*X := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    (ProfileSquares.asymptotics.and (h (16/δ/δ)))
  have hg := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hδ
  have ht := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul_atTop hδ
  filter_upwards [hg.eventually (eventually_ge_atTop (K:ℝ)),ht.eventually (eventually_ge_atTop 1),
    supply (by positivity : 0 ≤ a+1),ProfileSquares.asymptotics] with X hx hd hs hn
  change (K:ℝ) ≤ δ*X at hx
  change 1 ≤ δ*log X at hd
  let I := (failures P X).filter fun n : ℕ => δ*X ≤ (n:ℝ)
  have hu : (I.card:ℝ) ≤ δ*X := by
    refine FanDensity.cost (X:=X) (I:=I) (U:=candidates (a+1) X) hδ hn.1 hn.2.1 hs.2 ?_
    intro N hN
    obtain ⟨hN,hv⟩ := mem_filter.mp hN
    obtain ⟨hN,hb⟩ := mem_filter.mp hN
    obtain ⟨_,hu⟩ := mem_Icc.mp hN
    obtain ⟨hh,he⟩ := hK N (Nat.cast_le.mp (hx.trans hv))
    obtain ⟨hi,hj⟩ := box ha hh.1 hh.2.1 hu hv hd
    exact (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 16/δ/δ)).trans
      ((not_le.mp (mt he hb)).le.trans (Nat.cast_le.mpr (card_le_card hi)))
  have hv : failures P X ⊆ I ∪ Icc 1 ⌊δ*X⌋₊ := by
    intro N hN
    rcases le_total (δ*X) N with hh|hh
    · exact mem_union_left _ (mem_filter.mpr ⟨hN,hh⟩)
    exact mem_union_right _ (mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hN).1).1,Nat.le_floor hh⟩)
  have hw := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hv).trans (card_union_le _ _))
  rw [Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_add] at hw
  linarith only [hu,hw,Nat.floor_le (by positivity : 0 ≤ δ*X)]

end
end FanDensity
