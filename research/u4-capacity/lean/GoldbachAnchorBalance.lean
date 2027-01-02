import GoldbachAnchorSaturate

/-!
# All sufficiently small prime tests have zero discrepancy at the shared maximum
-/

namespace AnchorBalance
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open AnchorPack AnchorDemand AnchorWidths AnchorScale AnchorHoles AnchorUnit AnchorSaturate MarkedUniform CensusRows FanFactor SignalLift

variable {N p r x : ℕ} {C : ℝ} {D A : Finset ℕ}

theorem oblige (hs : Shape N D A) (ht : Principal C N D A)
    (hp : p.Prime) (hr : r.Prime) (hb : ((r*p:ℕ):ℝ) ≤ sqrt N)
    (hl : (mult A r).card = cap C N+1) (hx : x ∈ mult A p) (hn : ¬r ∣ x) : p ∈ D := by
  by_contra hu
  have hd : losses (r*p) D ⊆ {r} := by
    intro d hd
    obtain ⟨hd,he⟩ := mem_filter.mp hd
    have hv := (hs.1 d hd).1
    have hg := of_not_not (mt hv.coprime_iff_not_dvd.mpr he)
    rcases hv.dvd_mul.mp hg with h|h
    · exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hv hr).mp h)
    exact (hu (((Nat.prime_dvd_prime_iff_eq hv hp).mp h) ▸ hd)).elim
  have ha : insert x (mult A r) ⊆ losses (r*p) A := by
    intro y hy
    rcases mem_insert.mp hy with h|h
    · rw [h]
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1,Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨p,hp,(mem_filter.mp hx).2,dvd_mul_left _ _⟩⟩
    obtain ⟨h,hh⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨h,Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨r,hr,hh,dvd_mul_right _ _⟩⟩
  have hk := card_le_card ha
  rw [card_insert_of_notMem (show x ∉ mult A r from fun hm => hn (mem_filter.mp hm).2),hl] at hk
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr hk
  have h₂ := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hd).trans (card_singleton r).le)
  push_cast at h₁ h₂
  have h₃ := ht _ (Nat.mul_pos hr.pos hp.pos) hb
  rw [gap_formula _ hs.2.2.1,abs_le] at h₃
  have hv : tolerance C N < (cap C N:ℝ)+1 := Nat.lt_floor_add_one _
  linarith only [hv,h₁,h₂,h₃.1]

theorem zero (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A, Shape N D A → Principal C N D A →
      Best C N A → ∀ p : ℕ, p.Prime → (p:ℝ) ≤ reach C N →
        p ∈ D ∧ (mult A p).card = 1 ∧ gap p A D = 0 := by
  filter_upwards [AnchorUnit.isolated hc,AnchorSaturate.full hc,AnchorScale.ready hc,
    CensusWindow.ready hc,AnchorTiny.many hc le_rfl (by linarith)]
    with N hu hf h hw hm
  intro he D A hs ht ha p hp hl
  have hl' : (p:ℝ) ≤ reach (C+1) N :=
    hl.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hw.log1
      (show C+1 ≤ C+1+1 by linarith)) (by norm_num : (0:ℝ) ≤ 32))
  have hi := (hu he A ha p hp hl').1
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (mult A p).card by omega)
  obtain ⟨hx',hx''⟩ := hs.2.1 x (mem_filter.mp hx).1
  have : NeZero x := ⟨by omega⟩
  have h₁ := SignalLift.count (N:=N) (q:=x) (by exact_mod_cast hx''.1.le)
  have hz : (2:ℝ)*log N < (levelZ N:ℝ)^14 := by
    have hg := h.logs hc
    have hs := hg.1.trans hg.2.1
    have hh : 2*(levelZ N:ℝ) < (levelZ N:ℝ)^2 := by
      rw [sq]
      exact mul_lt_mul_of_pos_right (by linarith only [hg.2.2]) (zero_lt_one.trans_le hs)
    exact ((mul_le_mul_of_nonneg_left hg.2.1 (by norm_num : (0:ℝ)≤2)).trans_lt hh).trans_le
      (pow_le_pow_right₀ hs (by decide))
  have hg : x.primeFactors.card < (rich C N A).card :=
    lt_of_lt_of_le (by exact_mod_cast h₁.trans_lt hz : x.primeFactors.card < levelZ N ^ 14)
      (hm he A ha.1)
  obtain ⟨r,hr,hn⟩ := not_subset.mp (mt card_le_card hg.not_ge)
  have hd := (mem_filter.mp hr).1
  have hpr := (AnchorGain.eligible hc h (by linarith : C ≤ C+2) hw hd).prime
  have hb := (AnchorWidths.band hc h (by linarith : C ≤ C+2) hw hd).2.1 p hl
  have hpD := oblige hs ht hp hpr hb (hf he A ha r hr) hx (fun hh =>
    hn (Nat.mem_primeFactors.mpr ⟨hpr,hh,NeZero.ne _⟩))
  have heq : mult D p = {p} := by
    ext d
    rw [mem_singleton,mult,mem_filter]
    exact ⟨fun h => ((hs.1 d h.1).1.eq_one_or_self_of_dvd p h.2).resolve_left hp.ne_one |>.symm,
      by rintro rfl;exact ⟨hpD,dvd_refl _⟩⟩
  refine ⟨hpD,hi,?_⟩
  rw [gap,principal hp,principal hp,hs.2.2.1]
  unfold mult at hi heq
  rw [hi,heq,card_singleton,sub_self,norm_zero]

theorem same (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A, winner C N D A →
      ∀ p : ℕ, p.Prime → (p:ℝ) ≤ reach C N →
        p ∈ D ∧ (mult A p).card = 1 ∧ gap p A D = 0 := by
  filter_upwards [zero hc,AnchorDemand.top hc] with N h ht
  intro he D A hw
  exact h he D A hw.1 (CensusMaximum.implies hw.2.1) (ht he D A hw)

end
end AnchorBalance
