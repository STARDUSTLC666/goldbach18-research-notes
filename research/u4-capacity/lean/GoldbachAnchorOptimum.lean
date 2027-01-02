import GoldbachAnchorCount
import GoldbachAnchorMerge

/-!
# An exact factorization of the principal maximum on every admissible target
-/

namespace AnchorOptimum
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open AnchorPack AnchorDepth AnchorCount AnchorResidual AnchorDemand AnchorScale CensusRows CensusScreen CensusReserve FanFactor

variable {N : ℕ} {C : ℝ} {D A : Finset ℕ}

theorem common (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∃ A, residual C N A ∧ A.card = AnchorResidual.value C N ∧
      ∀ B, (∀ x ∈ B, deep C N x) → clean N B → Fits C N (A ∪ B) ∧ Disjoint A B := by
  filter_upwards [normalize hc,AnchorTiny.rigid hc,AnchorScale.ready hc,CensusScale.threshold hc]
    with N hn ht h hz
  intro he
  obtain ⟨A,ha,hv,hu⟩ := hn he
  exact ⟨A,ha,hv,fun _ hd hb => AnchorMerge.merge hc h hz.1 hz.2.2.2 ha hu
    (ht he A (AnchorResidual.stable ha hv)) hd hb⟩

theorem maximum_table (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N →
      ∃ A, Best C N A ∧ A.card = AnchorCount.maximum C N := by
  filter_upwards [common hc] with N h
  intro he
  obtain ⟨A,_,ha,hb⟩ := h he
  obtain ⟨B,hd,hu,hk⟩ := AnchorCount.choose C N
  obtain ⟨hf,hg⟩ := hb B hd hu
  have hh : (A ∪ B).card = AnchorCount.maximum C N := by
    rw [card_union_of_disjoint hg,ha,hk,AnchorCount.maximum]
  refine ⟨_,⟨hf,?_⟩,hh⟩
  intro T ht
  rw [hh]
  exact (Nat.le_add_right _ _).trans (AnchorCount.bound ht)

theorem plenty (hc : 0 ≤ C) (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, Even N → B * scale N ≤ AnchorCount.maximum C N := by
  filter_upwards [CensusRepack.large_reserve hc B,CensusReserve.common hc] with N hw hu
  intro he
  obtain ⟨U,hU⟩ := hu he
  have hh : Fits C N U := by
    refine ⟨CensusPairs.alone hU.1,?_⟩
    intro q hq hb
    exact (hU.2.1 q hq hb).trans (Nat.le_add_left _ _)
  exact (hw U hU).trans (Nat.cast_le.mpr ((Nat.le_add_right _ _).trans (AnchorCount.bound hh)))

theorem exact_size (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, PairFrequency.admissible C N →
      IsGreatest {k | possible C N k} (AnchorCount.maximum C N) ∧
      ∀ A, Fits C N A → A.card = AnchorCount.maximum C N →
        ∃ D, Shape N D A ∧ Principal C N D A := by
  obtain ⟨B,_,hw⟩ := lift_all hc
  filter_upwards [maximum_table hc,hw,plenty hc B] with N hm hl hb
  intro hh
  have h (A : Finset ℕ) (ha : Fits C N A) (he : A.card = AnchorCount.maximum C N) :=
    hl hh A ha ((hb hh.1).trans_eq (by rw [he]))
  obtain ⟨A,ha,hk⟩ := hm hh.1
  obtain ⟨D,hs,hp⟩ := h A ha.1 hk
  refine ⟨⟨⟨D,A,hs,hp,hs.2.2.1.trans hk⟩,?_⟩,h⟩
  rintro k ⟨D',A',hs',hp',rfl⟩
  rw [hs'.2.2.1]
  exact (Nat.le_add_right _ _).trans (AnchorCount.bound (project hs' hp'))

theorem precise (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A, Shape N D A → Tests C N D A →
      (winner C N D A ↔ missing C N A = ∅ ∧
        (A ∩ rest C N).card = AnchorResidual.value C N) := by
  filter_upwards [exact_size hc] with N h
  intro he D A hs ht
  have hw := (h ⟨he,D,A,hs,ht⟩).1
  have hp := CensusMaximum.implies ht
  obtain ⟨hi,hc'⟩ := accounting (project hs hp)
  constructor
  · intro hf
    have hh := (hf.2.2 _ hw.1).trans_eq hs.2.2.1
    rw [← card_eq_zero]
    omega
  rintro ⟨hm,ha⟩
  refine ⟨hs,ht,?_⟩
  intro k hk
  have hl := hw.2 (show k ∈ {j | possible C N j} from hk)
  rw [hm,card_empty,ha] at hc'
  rw [hs.2.2.1]
  omega

end
end AnchorOptimum
