import GoldbachAnchorMass

/-!
# Rigidity on exceptional targets and the size of the compulsory core
-/

namespace AnchorFinal
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open AnchorPack AnchorDepth AnchorCount AnchorResidual AnchorDemand AnchorForced CensusRows CensusAvoid FanFactor FanScale

variable {C H : ℝ}

theorem pins (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A, winner C N D A →
      fixed C N ⊆ A ∧ primesOut C N ⊆ D ∧
      ∀ p : ℕ, p.Prime → (p:ℝ) ≤ AnchorWidths.reach (C+1) N → (mult A p).card ≤ 1 := by
  filter_upwards [AnchorOptimum.exact_size hc,AnchorScale.ready hc,AnchorTiny.rigid hc,
    AnchorDemand.top hc] with N h hn ht hh
  intro he D A hw
  have hs := hw.1
  have hp := hw.2.1
  have hv := hw.2.2 _ (h ⟨he,D,A,hs,hp⟩).1.1
  obtain ⟨h₁,h₂⟩ := AnchorForced.loss hc hn hs (CensusMaximum.implies hp)
  refine ⟨sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)),
    sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)),?_⟩
  exact ht he A (AnchorGain.stable (hh he D A hw))

theorem sandwich (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (budget C N:ℝ) ≤ (fixed C N).card + 51*J N ∧
      (fixed C N).card ≤ AnchorCount.maximum C N ∧
      (AnchorCount.maximum C N:ℝ) ≤ budget C N + J N := by
  filter_upwards [CensusReserve.common hc,AnchorMass.narrow hc,AnchorOptimum.maximum_table hc,
    CensusCost.small_error (penalty C),FanSupply.errors,CensusExtend.factors_bound,
    AnchorScale.ready hc] with N hv hn hm hp hj hf hw
  intro he
  obtain ⟨U,hu⟩ := hv he
  have hk : Fits C N U := ⟨CensusPairs.alone hu.1,fun q hq hb =>
    (hu.2.1 q hq hb).trans (Nat.le_add_left _ _)⟩
  have ha : U.card ≤ AnchorCount.maximum C N :=
    (Nat.le_add_right _ _).trans (AnchorCount.bound hk)
  obtain ⟨A,hA,hx⟩ := hm he
  have hb := sizes hA.1
  rw [hx] at hb
  have hb' := Nat.cast_le (α:=ℝ) |>.mpr hb
  rw [Nat.cast_add] at hb'
  have hF := clean_fixed hw hc
  have hi : (fixed C N).card ≤ (slots C N).card := by
    apply card_le_card_of_injOn (EchoCap.key N)
    · exact fun x hx => mem_image.mpr ⟨x,(mem_filter.mp hx).1,rfl⟩
    exact inj hF
  exact ⟨by linarith only [hn he,Nat.cast_le (α:=ℝ) |>.mpr ha,hu.2.2.2,hp,hj.1],
    hi.trans (Nat.le_add_left _ _),by linarith only [hb',hf,hj.2.2]⟩

theorem lower (hc : 0 ≤ C) (hh : H < 4*(C+1)) :
    ∀ᶠ N : ℕ in atTop, Even N → H*V N ≤ (fixed C N).card := by
  obtain ⟨b,hb,hb'⟩ := exists_between hh
  filter_upwards [CensusAsymptotic.lower hc hb',FanScale.absorb hb 51,sandwich hc]
    with N hl ht hw
  intro he
  linarith only [hl,ht,(hw he).1]

theorem upper (hc : 0 ≤ C) (hh : 4*(C+1) < H) :
    ∀ᶠ N : ℕ in atTop, Even N → (fixed C N).card ≤ H*V N := by
  obtain ⟨b,hb,hb'⟩ := exists_between hh
  filter_upwards [CensusAsymptotic.upper hc hb,FanScale.absorb hb' 1,sandwich hc]
    with N hl ht hw
  intro he
  exact (Nat.cast_le.mpr (hw he).2.1).trans
    (by linarith only [hl,ht,(hw he).2.2])

theorem shape (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, PairFrequency.admissible C N →
      ∃ D, Shape N D (fixed C N) ∧ Principal C N D (fixed C N) := by
  obtain ⟨B,_,hB⟩ := AnchorDemand.lift_all hc
  filter_upwards [hB,AnchorOptimum.common hc,AnchorScale.ready hc,CensusCost.small_error B,
    lower hc (by linarith : 1 < 4*(C+1)),ProfileSquares.asymptotics]
    with N hLift h hn hb hu hw
  intro ha
  obtain ⟨A,_,_,hm⟩ := h ha.1
  have hh := hm (fixed C N) (fun _ hx => member.mp (mem_filter.mp hx).1) (clean_fixed hn hc)
  have hv : J N ≤ V N := le_mul_of_one_le_left (FanScale.positive hw.1 hw.2.1).le hw.2.2.1
  refine hLift ha _ (AnchorPack.monotone hh.1 subset_union_right) ?_
  linarith only [hb,hu ha.1,hv,(FanScale.positive hw.1 hw.2.1)]

theorem infinite (hc : 0 ≤ C)
    (hf : ∃ᶠ N : ℕ in atTop, Even N ∧ ∃ D A, Shape N D A ∧ Tests C N D A ∧
      J N ≤ ((A ∩ fixed C N).card:ℝ)) : ¬Published := by
  intro hp
  obtain ⟨B,_,hu⟩ := CensusFinal.from_published hp hc
  obtain ⟨N,⟨he,D,A,hs,ht,hi⟩,hn,hr,hw⟩ :=
    (hf.and_eventually (hu.and ((CensusCost.small_error B).and ProfileSquares.asymptotics))).exists
  have hh := hn he D A hs ht
  rw [hs.2.2.1] at hh
  have hsub := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card
    (show A ∩ fixed C N ⊆ A from inter_subset_left))
  linarith only [hi,hh,hr,hsub,FanScale.positive hw.1 hw.2.1]

end
end AnchorFinal
