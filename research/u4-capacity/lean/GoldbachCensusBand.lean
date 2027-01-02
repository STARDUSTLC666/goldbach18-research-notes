import GoldbachCensusWindow

/-!
# Quantitative prime counts for rows omitted by a short screen list
-/

namespace CensusBand
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open CensusScale CensusWindow FanScale

variable {N : ℕ} {C : ℝ}

theorem left_cost (h : Ready C N) :
    ((primes (left C N)).card:ℝ) ≤ countScale C N / 512 := by
  have hl := Real.log_le_log h.low_pos h.cut
  have hx := h.rising.trans hl
  have hu := zero_lt_one.trans_le h.log1
  have hb : 0 < low (C+1) N := by
    have hh := h.pos
    unfold left at hh
    linarith
  refine (h.pnt _ h.cut).2.trans ?_
  have ht := mul_le_mul_of_nonneg_left hx hb.le
  rw [show countScale C N / 512 = low (C+1) N / (log N * 512) by unfold countScale;ring]
  rw [div_le_div_iff₀ (by linarith only [h.hl,hx]) (by positivity)]
  unfold left at ht ⊢
  linarith only [ht,mul_nonneg hb.le hu.le]

theorem rows (h : Ready C N) :
    countScale C N / 128 ≤ ((dense C N).card:ℝ) := by
  have hh := h.cut.trans h.compare
  have hv := Real.log_le_log h.low_pos hh
  have hl := zero_lt_one.trans_le h.log1
  have hz := h.pos.trans_le h.compare
  have hr := h.range.trans
    (Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast h.nat)))
  have hu := Real.log_le_log hz hr
  have hi : primes (right C N) ⊆ dense C N ∪ primes (left C N) := by
    intro p hp
    by_cases he : p ∈ primes (left C N)
    · exact mem_union_right _ he
    exact mem_union_left _ (mem_sdiff.mpr ⟨hp,he⟩)
  have hc := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hi).trans (card_union_le _ _))
  rw [Nat.cast_add] at hc
  have hs : countScale C N / 64 ≤ ((primes (right C N)).card:ℝ) := by
    refine le_trans ?_ (h.pnt _ hh).1
    have ht : 0 < log (right C N) := by linarith only [h.rising,h.hl,hv]
    have he : countScale C N / 64 = right C N / (2 * log N) := by
      unfold countScale right
      ring
    rw [he]
    exact div_le_div_of_nonneg_left hz.le (by positivity)
      (mul_le_mul_of_nonneg_left hu (by norm_num))
  linarith only [hc,hs,left_cost h,Nat.cast_nonneg (α:=ℝ) (primes (left C N)).card]

theorem many (hc : 0 ≤ C) (h : Ready C N) :
    2*tolerance C N ≤ ((mates C N).card:ℝ) := by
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
  linarith only [hy,hv',hb,hh,hT]

theorem multiples (h : Ready C N) :
    ((primes (N / left C N)).card:ℝ) ≤ 16384*tolerance C N := by
  have hl := zero_lt_one.trans_le h.log1
  have hn := h.nat
  have ht : sqrt N ≤ (N:ℝ) / left C N :=
    (le_div_iff₀ h.pos).mpr ((mul_le_mul_of_nonneg_left
      (h.compare.trans h.range) (sqrt_nonneg _)).trans_eq (mul_self_sqrt (by positivity)))
  have hv := Real.log_le_log (by positivity) ht
  rw [Real.log_sqrt (Nat.cast_nonneg _)] at hv
  have hT : 0 ≤ tolerance C N := by unfold tolerance;positivity
  refine (h.pnt _ (h.cut.trans ((h.compare.trans h.range).trans ht))).2.trans ?_
  rw [div_le_iff₀ (by linarith only [hv,hl])]
  linarith only [(identity (C:=C) h.nat h.log1).2.1,mul_le_mul_of_nonneg_left hv hT]

end
end CensusBand
