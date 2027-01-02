import GoldbachAnchorUnit

/-!
# Rows filled to their exact individual capacities
-/

namespace AnchorSaturate
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open AnchorPack AnchorLine AnchorWidths AnchorHoles CensusRows CensusScale CensusWindow PrimeBand WholeEnergy CensusWeighted

variable {C : ℝ} {N r : ℕ} {A : Finset ℕ}

theorem mates_lower (hc : 0 ≤ C) (h : Ready C N) :
    7*tolerance C N ≤ ((mates C N).card:ℝ) := by
  have hs := h.large.1
  have hl := zero_lt_one.trans_le h.log1
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr h.nat
  have hp := (Real.sqrt_pos.mpr hn).trans_le hs
  have hu := h.cut.trans ((h.compare.trans h.range).trans hs)
  have hv := Real.log_le_log h.low_pos hu
  have ht : 0 < log (top C N) := by linarith only [h.rising,h.hl,hv]
  have hx := Real.log_le_log hp h.large.2
  have hT : 0 ≤ tolerance C N := by unfold tolerance;positivity
  have hb : 8*tolerance C N ≤ ((primes (top C N)).card:ℝ) := by
    refine le_trans ?_ (h.pnt _ hu).1
    rw [le_div_iff₀ (by positivity)]
    linarith only [(identity (C:=C) h.nat h.log1).2.2,mul_le_mul_of_nonneg_left hx hT]
  have hi : primes (top C N) ⊆ mates C N ∪ primes (sqrt N) := by
    intro p hp'
    by_cases he : p ∈ primes (sqrt N)
    · exact mem_union_right _ he
    exact mem_union_left _ (mem_sdiff.mpr ⟨hp',he⟩)
  have hv' := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hi).trans (card_union_le _ _))
  rw [Nat.cast_add] at hv'
  have hf : primes (sqrt N) ⊆ Ioc (0:ℕ) ⌊sqrt N⌋₊ := by
    intro p hp'
    obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hp'
    exact mem_Ioc.mpr ⟨hpr.pos,hle⟩
  have hw := card_le_card hf
  rw [Nat.card_Ioc,Nat.sub_zero] at hw
  have hy := (Nat.cast_le (α:=ℝ) |>.mpr hw).trans (Nat.floor_le (sqrt_nonneg N))
  have hh : sqrt N ≤ tolerance C N := le_mul_of_one_le_right (by positivity)
    (one_le_rpow h.log1 hc)
  linarith only [hy,hv',hb,hh]


theorem spare (hc : 0 ≤ C) (h : AnchorScale.Ready C N) (hw : Ready C N)
    (hr : r ∈ rich C N A) (ha : Fits C N A) : ∃ x, fresh N r A x := by
  obtain ⟨hm,hx⟩ := mem_filter.mp hr
  have hp := (mem_primes (sqrt_nonneg _)).mp (CensusCrop.members hw hm)
  have hk := quota ha hp.2 hp.1
  have hu := card_le_card_sdiff_add_card (s:=bag C N r) (t:=row (holes C N A) r ∪ mult A r)
  have ht := hu.trans (Nat.add_le_add_left (card_union_le _ _) _)
  have he : (bag C N r).card = (mates C N).card :=
    card_image_of_injective _ fun _ _ hh => Nat.eq_of_mul_eq_mul_left hp.2.pos hh
  rw [he] at ht
  have hh := Nat.cast_le (α:=ℝ) |>.mpr ht
  push_cast at hh
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr hk
  rw [Nat.cast_add,Nat.cast_one] at h₁
  have hT := (h.test hc).1
  have h₂ : (cap C N:ℝ) ≤ tolerance C N := Nat.floor_le (zero_le_one.trans hT)
  have hg : 0 < ((options C N r A).card:ℝ) := by
    unfold options
    linarith only [hh,hx,h₁,h₂,hT,mates_lower hc hw]
  obtain ⟨x,hy⟩ := card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp hg)
  exact ⟨x,(AnchorHoles.free hw ha hm hy).1⟩

theorem width_le (h : Ready C N) : width C N ≤ reach (C+1) N := by
  have hp := zero_lt_one.trans_le h.log1
  have he : (log N)^(C+1+1) = (log N)^(C+1)*log N := by rw [Real.rpow_add_one hp.ne']
  rw [width,reach,he,mul_left_comm 32,mul_comm 4096]
  exact mul_le_mul_of_nonneg_left (by linarith only [h.hl]) (by positivity)

theorem full (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ A, Best C N A → ∀ r ∈ rich C N A,
      (mult A r).card = cap C N+1 := by
  filter_upwards [AnchorScale.ready hc,CensusWindow.ready hc,AnchorTiny.rigid hc] with N h hw ht
  intro he A ha r hr
  have hl := (mem_filter.mp hr).1
  have hv := AnchorGain.eligible hc h (by linarith : C ≤ C+2) hw hl
  refine (quota ha.1 hv.prime hv.upper).antisymm ?_
  by_contra! hs
  obtain ⟨x,hx⟩ := spare hc h hw hr ha.1
  have hf : Fits C N (insert x A) := by
    refine ⟨insert_clean ha.1.1 hx,?_⟩
    intro q hq hb
    by_cases hh : x.Coprime q
    · refine le_trans (card_le_card ?_) (ha.1.2 q hq hb)
      intro n hn
      obtain ⟨hn,hn'⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨(mem_insert.mp hn).resolve_left (by rintro rfl;exact hn' hh),hn'⟩
    have hd := touches hx.1 hq hb hh
    let P := q.primeFactors.erase r
    have hu (p : ℕ) (hp : p ∈ P) : (mult A p).card ≤ 1 := by
      obtain ⟨hne,hp⟩ := mem_erase.mp hp
      obtain ⟨hp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
      exact ht he A (AnchorGain.stable ha) p hp
        (((hv.lone q hq hb hd p hp hpd).resolve_left hne).trans (width_le hw))
    have hi : badSet q (insert x A) ⊆ insert x (mult A r ∪ P.biUnion (mult A)) := by
      intro n hn
      obtain ⟨hn,hn'⟩ := mem_filter.mp hn
      rcases mem_insert.mp hn with he|hn
      · exact mem_insert.mpr (Or.inl he)
      obtain ⟨p,hp,hpn,hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn'
      refine mem_insert_of_mem ?_
      by_cases hg : p = r
      · exact mem_union_left _ (mem_filter.mpr ⟨hn,hg ▸ hpn⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨p,
        mem_erase.mpr ⟨hg,Nat.mem_primeFactors.mpr ⟨hp,hpd,hq.ne'⟩⟩,mem_filter.mpr ⟨hn,hpn⟩⟩)
    have hj := AnchorDemand.grouped P A 1 hu
    rw [mul_one] at hj
    have hk := (card_le_card hi).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) 1))
    have hP : P.card + 1 = q.primeFactors.card := card_erase_add_one
      (Nat.mem_primeFactors.mpr ⟨hv.prime,hd,hq.ne'⟩)
    unfold charge
    omega
  have hh := ha.2 _ hf
  rw [card_insert_of_notMem hx.2.2.1] at hh
  omega

end
end AnchorSaturate
