import GoldbachAnchorDemand
import GoldbachAnchorLine

/-!
# Counting rows with enough additional slots
-/

namespace AnchorHoles
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open AnchorPack AnchorDemand AnchorLine CensusRows CensusScale CensusWindow CensusBulk CensusAvoid PrimeBand FanScale

def holes (a : ℝ) (N : ℕ) (A : Finset ℕ) :=
  blocked a N ∪ (smallHit a N A).image (fun y => N-y)

def rich (a : ℝ) (N : ℕ) (A : Finset ℕ) := (dense a N).filter fun r =>
  ((row (holes a N A) r).card:ℝ) ≤ tolerance a N

def bag (a : ℝ) (N r : ℕ) := (mates a N).image (fun s => r*s)

def options (a : ℝ) (N r : ℕ) (A : Finset ℕ) :=
  bag a N r \ (row (holes a N A) r ∪ mult A r)

variable {C a : ℝ} {N r x : ℕ} {A : Finset ℕ}

theorem blocked_cost (hc : 0 ≤ C) (ha : C ≤ a) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ A, Fits C N A →
    ((holes a N A).card:ℝ) ≤ penalty a * scale N := by
  filter_upwards [CensusAvoid.cost (hc.trans ha),tiny_count hc ha,PrismScale.ready (hc.trans ha)]
    with N h ht hn
  intro he A hA
  have hi := (card_union_le (blocked a N) ((smallHit a N A).image (fun y => N-y))).trans
    (Nat.add_le_add_left card_image_le _)
  have hv := Nat.cast_le (α:=ℝ) |>.mpr hi
  rw [Nat.cast_add] at hv
  unfold holes penalty
  linarith only [hv,h he,ht A hA,hn.signs.2.2]

theorem many (hc : 0 ≤ C) (ha : C ≤ a) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ A, Fits C N A →
      countScale a N ≤ 256*((rich a N A).card:ℝ) := by
  filter_upwards [blocked_cost hc ha,CensusWindow.ready (hc.trans ha),
    CensusCost.small_error (penalty a)] with N h hw hx
  intro he A hA
  let I := dense a N \ rich a N A
  have hi : I.card * tolerance a N ≤ ((holes a N A).card:ℝ) := by
    have ht (r : ℕ) (hr : r ∈ I) : tolerance a N ≤ ((row (holes a N A) r).card:ℝ) := by
      obtain ⟨hm,hu⟩ := mem_sdiff.mp hr
      exact le_of_not_ge fun hv => hu (mem_filter.mpr ⟨hm,hv⟩)
    have hb := sum_le_sum ht
    rw [sum_const,nsmul_eq_mul,← Nat.cast_sum] at hb
    refine hb.trans (Nat.cast_le.mpr ?_)
    unfold row
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  have heq : I.card + (rich a N A).card = (dense a N).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have heq' := congrArg (Nat.cast (R:=ℝ)) heq
  rw [Nat.cast_add] at heq'
  have hl := zero_lt_one.trans_le hw.log1
  have ht : 0 < tolerance a N := by have := hw.nat;unfold tolerance;positivity
  have hj := (CensusWindow.identity (C:=a) hw.nat hw.log1).1
  have hb : (I.card:ℝ) ≤ countScale a N/512 := by
    apply le_of_mul_le_mul_right _ ht
    linarith only [hi,h he A hA,hx,hj]
  have hp := CensusBand.rows hw
  have hv : 0 ≤ countScale a N := by rw [countScale,(basic hw.log1).1];positivity
  linarith only [hp,hv,hb,heq']

theorem spec (h : Ready a N) (hr : r ∈ dense a N) (hx : x ∈ bag a N r) :
    single N r x ∧ x ∈ large a N := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
  have ht := h.pos.trans_le h.compare
  obtain ⟨hl,hu,hp⟩ := (mem_band h.pos.le ht.le).mp hr
  obtain ⟨hs',hm,hpr⟩ := (mem_band (sqrt_nonneg _) ((sqrt_nonneg _).trans h.large.1)).mp hs
  have hb := (le_div_iff₀ (by positivity : 0 < 2*right a N)).mp hm
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr h.nat
  have hj := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) s)
  have hv : r*s < N := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    rw [Nat.cast_mul]
    linarith only [hb,hn,hj]
  have hw := product hp (hu.trans h.range) hpr hs' hv
  refine ⟨hw,mem_filter.mpr ⟨hw.1,?_⟩⟩
  rw [hw.2.1]
  exact fun he => (h.cut.trans_lt hl).not_ge ((mem_primes h.low_pos.le).mp he).1

theorem free (h : Ready a N) (hf : Fits C N A) (hr : r ∈ dense a N)
    (hx : x ∈ options a N r A) :
    fresh N r A x ∧ N-x ∉ large a N := by
  obtain ⟨hx,hb⟩ := mem_sdiff.mp hx
  obtain ⟨hs,hl⟩ := spec h hr hx
  have hn : x ∉ holes a N A := fun he => hb (mem_union_left _
    (mem_filter.mpr ⟨he,hs.2.1⟩))
  have hg : N-x ∉ large a N := fun he => hn (mem_union_left _
    (mem_filter.mpr ⟨hl,Or.inr he⟩))
  refine ⟨⟨hs,fun he => hg (by rw [show N-x=x by omega];exact hl),?_,?_⟩,hg⟩
  · intro ha
    exact hb (mem_union_right _ (mem_filter.mpr ⟨ha,hs.2.1 ▸ Nat.minFac_dvd x⟩))
  intro ha
  have hp : (N-x).minFac ∈ tiny a N := of_not_not fun he =>
    hg (mem_filter.mpr ⟨hf.1.1 ha,he⟩)
  have ht : N-x ∈ smallHit a N A := mem_biUnion.mpr
    ⟨_,hp,mem_filter.mpr ⟨ha,Nat.minFac_dvd _⟩⟩
  have hu := (mem_Ioo.mp (mem_filter.mp hs.1).1).2
  exact hn (mem_union_right _ (mem_image.mpr ⟨_,ht,by omega⟩))

theorem enough (h : Ready a N) (hc : 0 ≤ C) (hg : C+1 ≤ a)
    (hf : Fits C N A) (hr : r ∈ rich a N A) :
    cap C N + 1 ≤ (options a N r A).card := by
  obtain ⟨hr,hx⟩ := mem_filter.mp hr
  have hp := (mem_primes (sqrt_nonneg _)).mp (CensusCrop.members h hr)
  have hk := quota hf hp.2 hp.1
  have hu := card_le_card_sdiff_add_card (s:=bag a N r) (t:=row (holes a N A) r ∪ mult A r)
  have ht := hu.trans (Nat.add_le_add_left (card_union_le _ _) _)
  have he : (bag a N r).card = (mates a N).card :=
    card_image_of_injective _ fun _ _ hh => Nat.eq_of_mul_eq_mul_left hp.2.pos hh
  rw [he] at ht
  have hh := Nat.cast_le (α:=ℝ) |>.mpr ht
  push_cast at hh
  have hL := zero_lt_one.trans_le h.log1
  have hT : 1 ≤ tolerance C N := one_le_mul_of_one_le_of_one_le
    (Real.one_le_sqrt.mpr (by exact_mod_cast h.nat)) (one_le_rpow h.log1 hc)
  have hd : 4*tolerance C N ≤ tolerance a N := by
    have h₁ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h.log1 hg)
      (sqrt_nonneg N)
    rw [Real.rpow_add_one hL.ne',← mul_assoc] at h₁
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (by linarith only [h.hl] : 4 ≤ log N)
      (zero_le_one.trans hT)).trans h₁
  have hm := CensusBand.many (by linarith : 0 ≤ a) h
  have ht' := Nat.cast_le (α:=ℝ) |>.mpr hk
  have hc' : (cap C N:ℝ) ≤ tolerance C N := Nat.floor_le (zero_le_one.trans hT)
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_add,Nat.cast_one] at ht' ⊢
  unfold options
  linarith only [hd,hm,ht',hh,hx,hc',hT]

end
end AnchorHoles
