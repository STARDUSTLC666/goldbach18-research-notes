import GoldbachAnchorOptimum
import GoldbachAnchorForced

/-!
# A fixed set independent of the deletion and addition tables
-/

namespace AnchorMass
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open AnchorPack AnchorScale AnchorDepth AnchorResidual AnchorCount AnchorForced MarkedUniform CensusScale CensusRows PrimeBand FanScale

variable {C : ℝ} {N : ℕ}

theorem short (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, (AnchorResidual.value C N:ℝ) ≤ 48*J N := by
  filter_upwards [CensusScale.threshold hc,AnchorScale.ready hc] with N h hn
  obtain ⟨A,ha,hv⟩ := exists_best C N
  have hi : A ⊆ (active C N).biUnion (mult A) := by
    intro n hx
    have hm := ha.1.1.1 hx
    have ht : (n.minFac:ℝ) ≤ CensusScale.cut C N := by
      rcases (mem_filter.mp (ha.2 hx)).2 with hl|hl
      · exact (Nat.cast_le.mpr hl).trans (AnchorDepth.bounds hc hn).1
      exact le_of_not_gt fun hs => hl.1 ⟨hm,ha.1.1.2 n hx n hx,hs⟩
    have hp := Nat.minFac_prime (mem_Ioo.mp (mem_filter.mp hm).1).1.ne'
    exact mem_biUnion.mpr ⟨n.minFac,(mem_primes h.1.le).mpr ⟨ht,hp⟩,
      mem_filter.mpr ⟨hx,Nat.minFac_dvd _⟩⟩
  have hh := AnchorDemand.grouped (active C N) A (cap C N+1) (fun p hp => by
    obtain ⟨hl,hpr⟩ := (mem_primes h.1.le).mp hp
    exact quota ha.1 hpr (hl.trans h.2.1))
  have hm := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hi).trans hh)
  rw [hv,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hm
  have ht := (hn.test hc).1
  have he : (cap C N:ℝ)+1 ≤ 2*tolerance C N := by
    have hl : (cap C N:ℝ) ≤ tolerance C N := Nat.floor_le (zero_le_one.trans ht)
    linarith only [ht,hl]
  have hx := mul_le_mul h.2.2.1 he (by positivity) ((Nat.cast_nonneg _).trans h.2.2.1)
  linarith only [hm,hx,(CensusWindow.identity (C:=C) hn.nat.le (hn.logs hc).1).1]

theorem lose (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N →
    ((coreSet C N \ fixed C N).card:ℝ) ≤ 48*FreeMain.coeff C*scale N + ProfileTransfer.unitError N := by
  filter_upwards [CensusSieve.point hc,AnchorScale.ready hc,CensusWindow.ready hc]
    with N hh h hw
  intro he
  have hz := (h.logs hc).1.trans (h.logs hc).2.1
  have hl : bottom C N ≤ CensusScale.cut C N := by
    have hv := hw.cut
    unfold CensusWindow.left at hv
    unfold CensusScale.cut
    linarith only [hv,hw.low_pos]
  have hi : coreSet C N \ fixed C N ⊆
      FreeSieve.kept N 1 (CensusBulk.large C N) (range 1) (fun _ => EchoSieve.rule he) := by
    intro x hx
    obtain ⟨hx,hb⟩ := mem_sdiff.mp hx
    have hd := AnchorCount.member.mp hx
    have ht := (mem_Ioo.mp (mem_filter.mp hd.1).1).2
    have hm : N-x ∈ columns N ∧ small N < (N-x).minFac :=
      of_not_not fun hu => hb (mem_filter.mpr ⟨hx,hu⟩)
    have hv : x ∈ CensusBulk.large C N := mem_filter.mpr ⟨hd.1,fun hu =>
      hd.2.2.not_ge (((mem_primes hw.low_pos.le).mp hu).1.trans hl)⟩
    refine mem_filter.mpr ⟨hv,by simp [Nat.mod_one],?_⟩
    rw [Nat.div_one]
    intro p hp
    obtain ⟨hp,hpr⟩ := Nat.mem_primesLE.mp hp
    constructor
    · intro hq
      have hg : p ∣ x := Nat.modEq_zero_iff_dvd.mp hq
      exact (AnchorMerge.least hd hpr hg).not_ge
        ((Nat.cast_le.mpr hp).trans (AnchorDepth.bounds hc h).2.1)
    intro hq
    change x ≡ N [MOD p] at hq
    have he' := Nat.minFac_le_of_dvd hpr.two_le ((Nat.modEq_iff_dvd' ht.le).mp hq)
    have hx' : levelZ N ≤ small N := le_self_pow₀
      (show 1 ≤ levelZ N by exact_mod_cast hz) (by decide : (10:ℕ) ≠ 0)
    exact hm.2.not_ge (he'.trans (hp.trans hx'))
  exact (Nat.cast_le.mpr (card_le_card hi)).trans (hh N h.nat.le (by have := h.nat;omega) he)

theorem narrow (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N →
    (AnchorCount.maximum C N:ℝ) ≤ (fixed C N).card + 50*J N := by
  filter_upwards [short hc,lose hc,CensusCost.small_error (48*FreeMain.coeff C),
    FanSupply.errors] with N h ht he hs
  intro hv
  have hi := Nat.cast_le (α:=ℝ) |>.mpr
    ((show (slots C N).card ≤ (coreSet C N).card from card_image_le).trans
      (card_le_card_sdiff_add_card (t:=fixed C N)))
  rw [Nat.cast_add] at hi
  rw [AnchorCount.maximum,Nat.cast_add]
  linarith only [hi,h,ht hv,he,hs.1,hs.2.1]

theorem outside (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ A, Fits C N A →
      ((A \ fixed C N).card:ℝ) ≤ 50*J N := by
  filter_upwards [narrow hc,AnchorScale.ready hc] with N h hn
  intro he A ha
  have hb := (Nat.add_le_add_left (unpaid hc hn ha) A.card).trans (AnchorCount.bound ha)
  have h₁ := card_sdiff_add_card_inter A (fixed C N)
  have h₂ := card_sdiff_add_card_inter (fixed C N) A
  rw [inter_comm] at h₂
  have hu : (A \ fixed C N).card + (fixed C N).card ≤ AnchorCount.maximum C N := by omega
  have ht := Nat.cast_le (α:=ℝ) |>.mpr hu
  rw [Nat.cast_add] at ht
  linarith only [ht,h he]

end
end AnchorMass
