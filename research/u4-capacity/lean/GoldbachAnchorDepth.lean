import GoldbachAnchorSupply
import GoldbachAnchorTiny

/-!
# The deep composites and their available prime cofactors
-/

namespace AnchorDepth
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open AnchorScale AnchorSupply AnchorPack AnchorLine AnchorWidths MarkedUniform CensusRows CensusScale

def deep (C : ℝ) (N x : ℕ) : Prop :=
  x ∈ columns N ∧ x+x ≠ N ∧ cut C N < x.minFac

def coreSet (C : ℝ) (N : ℕ) := (columns N).filter (deep C N)
def slots (C : ℝ) (N : ℕ) := (coreSet C N).image (EchoCap.key N)
def rest (C : ℝ) (N : ℕ) := (columns N).filter fun x =>
  x.minFac ≤ small N ∨ (¬deep C N x ∧ ¬deep C N (N-x))

def tidy (N x : ℕ) : Prop :=
  small N < x.minFac ∨ ∃ r ≤ small N, single N r x ∧ guarded N x

variable {N p x : ℕ} {C : ℝ}

theorem bounds (hc : 0 ≤ C) (h : Ready C N) :
    (small N:ℝ) ≤ cut C N ∧ (levelZ N:ℝ) ≤ cut C N ∧
      sqrt N ≤ cut C N * (log N)^(C+1) := by
  obtain ⟨hl,hL,hz⟩ := h.logs hc
  have hp := zero_lt_one.trans_le hl
  have hv := hl.trans hL
  have hu := (Real.rpow_le_rpow_of_exponent_le hl
    (by linarith : C+1 ≤ C+5)).trans h.logbound
  have ht : sqrt N ≤ cut C N * (log N)^(C+1) := by
    rw [cut,(FanScale.basic hl).1,mul_assoc,div_mul_cancel₀ _ (by positivity)]
    linarith only [sqrt_nonneg (N:ℝ)]
  have hs : (small N:ℝ) ≤ cut C N := by
    apply le_of_mul_le_mul_right _ (show 0 < log N^(C+1) by positivity)
    refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans ?_
    rw [small,Nat.cast_pow,← pow_succ]
    exact (pow_le_pow_right₀ hv (by decide : (10:ℕ)+1 ≤ 16)).trans ((h.root hc).1.trans ht)
  exact ⟨hs,le_trans (by rw [small,Nat.cast_pow];exact le_self_pow₀ hv (by decide)) hs,ht⟩

theorem upper (hc : 0 ≤ C) (h : Ready C N) (hp : cut C N < p) (hx : x < N) :
    x/p ≤ small N ^ 2 := by
  have hl := h.logs hc
  have hpos := zero_lt_one.trans_le hl.1
  have ht := (bounds hc h).2.2
  have hv := (Real.rpow_le_rpow_of_exponent_le hl.1
    (by linarith : C+1 ≤ C+5)).trans h.logbound
  have hz := hl.1.trans hl.2.1
  have hi := ht.trans (mul_le_mul hp.le hv (by positivity)
    (Nat.cast_nonneg _))
  have hb := mul_le_mul hi (h.root hc).2 (sqrt_nonneg _) (by positivity)
  rw [Real.mul_self_sqrt (by positivity),mul_assoc,← pow_succ'] at hb
  have he : N ≤ p * small N ^ 2 := by
    have hh := hb.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hz (by decide : (17:ℕ)+1 ≤ 10*2)) (Nat.cast_nonneg _))
    rw [pow_mul (levelZ N:ℝ) 10 2] at hh
    unfold small
    exact_mod_cast hh
  have hp' : 0 < p := Nat.cast_pos (α:=ℝ) |>.mp
    (lt_of_le_of_lt ((Nat.cast_nonneg _).trans (bounds hc h).1) hp)
  exact Nat.le_of_mul_le_mul_left ((Nat.mul_div_le x p).trans (hx.le.trans he)) hp'

theorem cofactor (hc : 0 ≤ C) (h : Ready C N)
    (hx : x ∈ columns N) (hu : small N < x.minFac)
    (hp : p.Prime) (hb : cut C N < p) (hd : p ∣ x) : (x/p).Prime := by
  obtain ⟨hm,hn⟩ := mem_filter.mp hx
  obtain ⟨hl,ht⟩ := mem_Ioo.mp hm
  have ho : x/p ≠ 1 := by
    intro he
    have hi := Nat.mul_div_cancel' hd
    rw [he,mul_one] at hi
    exact hn (hi ▸ hp)
  by_contra he
  have hp0 : 0 < x/p := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.pos
  have hv := (Nat.minFac_sq_le_self hp0 he).trans (upper hc h hb ht)
  have hq : (x/p).minFac ≤ small N :=
    le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _) hv
  have hd' : x/p ∣ x := ⟨p,(Nat.div_mul_cancel hd).symm⟩
  have hw := Nat.minFac_le_of_dvd (Nat.minFac_prime ho).two_le
    ((Nat.minFac_dvd _).trans hd')
  exact hu.not_ge (hw.trans hq)

theorem guarded_out (hc : 0 ≤ C) (h : Ready C N) (hx : guarded N x) :
    ¬deep C N (N-x) := by
  rintro ⟨hm,_,hp⟩
  obtain ⟨t,ht,hd⟩ := hx
  obtain ⟨hl,hpr⟩ := Nat.mem_primesLE.mp ht
  have hv := Nat.cast_le (α:=ℝ) |>.mpr ((Nat.minFac_le_of_dvd hpr.two_le hd).trans hl)
  exact hp.not_ge (hv.trans (bounds hc h).2.1)

theorem separate (hc : 0 ≤ C) (h : Ready C N) (ha : x ∈ rest C N) (ht : tidy N x) :
    ¬deep C N x ∧ ¬deep C N (N-x) := by
  obtain ⟨_,ha⟩ := mem_filter.mp ha
  rcases ha with hx|hx
  · obtain ⟨_,_,_,hg⟩ := ht.resolve_left hx.not_gt
    exact ⟨fun hd => hd.2.2.not_ge
      ((Nat.cast_le.mpr hx).trans (bounds hc h).1),guarded_out hc h hg⟩
  exact hx

end
end AnchorDepth
