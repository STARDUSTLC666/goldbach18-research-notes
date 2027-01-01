import GoldbachSignalEstimate

/-!
# Three unconditional high-conductor criteria for the exact U4 statement
-/

namespace SignalRemaining
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ArithmeticFunction.vonMangoldt ComplexConjugate
noncomputable section

open SignalEstimate SignalCross Restorable

def Restricted : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A → score N D A ≤ B * scale N

def PrimeBound (b : Bool) : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A → correlation N D A b ≤ B * scale N

def Select : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∃ b : Bool, correlation N D A b ≤ B * scale N

theorem exact_pool : Published ↔ Restricted := by
  rw [ExplicitCertificates.exact_free]
  constructor
  · intro h C hc
    obtain ⟨B,hB,hb⟩ := h C hc
    refine ⟨B+3,by positivity,?_⟩
    filter_upwards [hb,free_close hc] with N h ht
    intro hz he D A hs hu
    linarith only [h he D A hs hu,(abs_le.mp (ht hz D A hs hu)).1]
  intro h C hc
  obtain ⟨B,hB,hb⟩ := h C hc
  refine ⟨B+3,by positivity,?_⟩
  filter_upwards [hb,free_close hc,eventually_gt_atTop 0] with N h ht hn
  intro he D A hs hu
  have hz : NeZero N := ⟨hn.ne'⟩
  linarith only [h hz he D A hs hu,(abs_le.mp (ht hz D A hs hu)).2]

theorem necessary (h : Published) (b : Bool) : PrimeBound b := by
  intro C hc
  obtain ⟨M,hM,hm⟩ := SignalEstimate.close hc
  obtain ⟨B,H,hB,_,hb⟩ := h C hc
  refine ⟨B+M,by positivity,?_⟩
  filter_upwards [hm,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop H)]
    with N h ht
  intro hz he D A hs hu
  have hp := hb N D A he ht hs.1 hs.2.1 hs.2.2.1
    ((PrimitiveTests.shape_pair N D A).mpr hs.2.2.2) hu
  have hv : (D.card:ℝ) ≤ B * scale N := hp.trans_eq (by unfold scale; ring)
  linarith only [hv,(abs_le.mp (h hz he D A hs hu b)).1]

theorem select_of {b : Bool} (h : PrimeBound b) : Select := by
  intro C hc
  obtain ⟨B,hB,hb⟩ := h C hc
  refine ⟨B,hB,?_⟩
  filter_upwards [hb] with N hn
  exact fun hz he D A hs ht => ⟨b,hn hz he D A hs ht⟩

theorem sufficient (h : Select) : Published := by
  apply ExplicitCertificates.exact_free.mpr
  intro C hc
  obtain ⟨M,hM,hm⟩ := SignalEstimate.close hc
  obtain ⟨B,hB,hb⟩ := h C hc
  refine ⟨B+M,by positivity,?_⟩
  filter_upwards [hm,hb,eventually_gt_atTop 0] with N h ht hn
  intro he D A hs hu
  have hz : NeZero N := ⟨hn.ne'⟩
  obtain ⟨b,hb⟩ := ht hz he D A hs hu
  have hv : ((free N D A).card:ℝ) ≤ D.card :=
    Nat.cast_le.mpr (card_le_card sdiff_subset)
  linarith only [hv,hb,(abs_le.mp (h hz he D A hs hu b)).2]

theorem exact_select : Published ↔ Select :=
  ⟨fun h => select_of (necessary h true),sufficient⟩

theorem exact_parity (b : Bool) : Published ↔ PrimeBound b :=
  ⟨fun h => necessary h b,fun h => sufficient (select_of h)⟩

end
end SignalRemaining
