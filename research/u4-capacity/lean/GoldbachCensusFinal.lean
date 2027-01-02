import GoldbachCensusMaximum
import GoldbachCensusRepack

/-!
# Sharing additions with a near-maximum principal replacement
-/

namespace CensusFinal
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open CensusRows CensusReserve CensusRepack CensusAvoid FanFactor

def sharing : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D' U, Shape N D' U → Principal C N D' U → reserve C N U →
      ∀ D A, Shape N D A → Tests C N D A → ((A ∩ U).card:ℝ) ≤ B*scale N

def sameMax (C : ℝ) (N : ℕ) : Prop :=
  ∃ D A, Shape N D A ∧ Tests C N D A ∧ ∀ k, possible C N k → k ≤ D.card

theorem from_published (h : Published) {C : ℝ} (hc : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ D A, Shape N D A → Tests C N D A → (D.card:ℝ) ≤ B*scale N := by
  obtain ⟨B,H,hB,_,hu⟩ := h C hc
  refine ⟨B,hB,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop H)]
    with N hn
  intro he D A hs ht
  exact (hu N D A he hn hs.1 hs.2.1 hs.2.2.1
    ((PrimitiveTests.shape_pair N D A).mpr hs.2.2.2) ht).trans_eq (by unfold scale;ring)

theorem equivalent : Published ↔ sharing := by
  constructor
  · intro h C hc
    obtain ⟨B,hb,hu⟩ := from_published h hc
    refine ⟨B,hb,?_⟩
    filter_upwards [hu] with N hn
    intro he D' U _ _ _ D A hs ht
    have hx := hn he D A hs ht
    rw [hs.2.2.1] at hx
    exact (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans hx
  intro h
  apply ExplicitCertificates.exact_free.mpr
  intro C hc
  obtain ⟨B,hb,hu⟩ := h C hc
  refine ⟨B+penalty C+1,by unfold penalty FreeMain.coeff;positivity,?_⟩
  filter_upwards [hu,extension hc] with N hn hw
  intro he D A hs ht
  obtain ⟨D',U,hs',hp,hr,_,_,hx⟩ := hw he D A hs ht
  have hh := hn he D' U hs' hp hr D A hs ht
  refine (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans ?_
  rw [hs.2.2.1]
  have ha := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_inter A U)
  rw [Nat.cast_add] at ha
  unfold closeTo at hx
  linarith only [hh,ha,hx]

theorem separation (h : Published) {C δ : ℝ} (hc : 0 ≤ C) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A, Shape N D A → Tests C N D A →
      ∃ k : ℕ, possible C N k ∧ (D.card:ℝ) < δ*k := by
  obtain ⟨B,hB,hh⟩ := from_published h hc
  filter_upwards [hh,extension hc,large_reserve hc ((B+1)/δ),
    PrismScale.ready hc] with N hb hr hu hn
  intro he D A hs ht
  obtain ⟨D',U,hs',hp,hU,_⟩ := hr he D A hs ht
  refine ⟨U.card,⟨D',U,hs',hp,hs'.2.2.1⟩,?_⟩
  have hw := hu U hU
  rw [div_mul_eq_mul_div,div_le_iff₀ hd] at hw
  linarith only [hw,hb he D A hs ht,hn.signs.2.2]

theorem infinite {C : ℝ} (hc : 0 ≤ C)
    (hf : ∃ᶠ N : ℕ in atTop, Even N ∧ sameMax C N) : ¬Published := by
  intro hp
  obtain ⟨N,⟨he,D,A,hs,ht,hu⟩,hn⟩ :=
    (hf.and_eventually (separation hp hc (by norm_num : (0:ℝ) < 1))).exists
  obtain ⟨k,hk,hh⟩ := hn he D A hs ht
  rw [one_mul] at hh
  exact hh.not_ge (Nat.cast_le.mpr (hu k hk))

end
end CensusFinal
