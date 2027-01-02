import GoldbachAnchorSieve
import GoldbachAnchorDemand
import GoldbachAnchorLine

/-!
# Counting replacement primes outside the two forbidden residues
-/

namespace AnchorRoom
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open AnchorPack AnchorLine AnchorDemand AnchorScale AnchorSieve MarkedUniform CensusRows PrimeBand

def smallLoss (N : ℕ) (A : Finset ℕ) := (levelZ N).primesLE.biUnion (mult A)

variable {C : ℝ} {N r s : ℕ} {A : Finset ℕ}

theorem minor (hc : 0 ≤ C) (h : Ready C N) :
    (small N:ℝ) ≤ sqrt N ∧ (levelZ N:ℝ) ≤ sqrt N ∧ (edge N:ℝ) ≤ N := by
  have hz := (h.logs hc).1.trans (h.logs hc).2.1
  unfold small edge
  rw [Nat.cast_pow,Nat.cast_pow]
  exact ⟨(pow_le_pow_right₀ hz (by decide : (10:ℕ) ≤ 16)).trans (h.root hc).1,
    (le_self_pow₀ hz (by decide : (16:ℕ) ≠ 0)).trans (h.root hc).1,
    (pow_le_pow_right₀ hz (by decide : (21:ℕ) ≤ 32)).trans h.low⟩

theorem numbers {z : ℕ} (hz : 2 < z) (hn : z^32 ≤ N)
    (hr : r ≤ z^10) (hs : s ≤ z^21) : r*s + r*s < N := by
  have hu : r*s ≤ z ^ 31 := (Nat.mul_le_mul hr hs).trans_eq (pow_add z 10 21).symm
  rw [← two_mul]
  have ht := Nat.mul_lt_mul_of_pos_right hz (by positivity : 0 < z ^ 31)
  rw [← pow_succ'] at ht
  exact (Nat.mul_le_mul_left 2 hu).trans_lt (ht.trans_le hn)

theorem low_half (hc : 0 ≤ C) (h : Ready C N) (hr : r ≤ small N) (hs : s ≤ edge N) :
    r*s + r*s < N := by
  have hn : (levelZ N)^32 ≤ N := by exact_mod_cast h.low
  have hz : 2 < levelZ N := by exact_mod_cast (show (2:ℝ) < levelZ N by linarith only [(h.logs hc).2.2])
  exact numbers hz hn hr hs

theorem trim (hc : 0 ≤ C) (h : Ready C N) (hf : Fits C N A) :
    (smallLoss N A).card ≤ levelZ N * (cap C N + 1) := by
  have hb : (levelZ N).primesLE.card ≤ levelZ N := by
    have hs : (levelZ N).primesLE ⊆ Ioc 0 (levelZ N) := by
      intro p hp
      obtain ⟨hl,hp⟩ := Nat.mem_primesLE.mp hp
      exact mem_Ioc.mpr ⟨hp.pos,hl⟩
    simpa using card_le_card hs
  refine (grouped (levelZ N).primesLE A (cap C N + 1) ?_).trans (Nat.mul_le_mul_right _ hb)
  intro p hp
  obtain ⟨hl,hp⟩ := Nat.mem_primesLE.mp hp
  exact quota hf hp ((Nat.cast_le.mpr hl).trans (minor hc h).2.1)

theorem plentiful (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ he : Even N, ∀ r : ℕ, r.Prime →
      ⌊sqrt N⌋₊ + (remain he r).card + (cap C N+1) + levelZ N * (cap C N+1) + 1 <
        (edge N).primesLE.card := by
  have hg : Tendsto (fun N : ℕ => (edge N:ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ TwistLevels.grow
    filter_upwards [AnchorScale.ready hc] with N h
    have hl := h.logs hc
    rw [edge,Nat.cast_pow]
    exact hl.2.1.trans (le_self_pow₀ (hl.1.trans hl.2.1) (by decide))
  filter_upwards [AnchorScale.ready hc,AnchorSieve.interval,hg.eventually pi_bounds,
    hg.eventually (eventually_gt_atTop 1)] with N h hi hp h1
  intro he r hr
  have hx : 1 < (edge N:ℝ) := h1
  have hp' : (edge N:ℝ)/(2*log (edge N)) ≤ (edge N).primesLE.card := by
    simpa only [primes,Nat.floor_natCast] using hp.1
  have hm := Real.log_le_log (zero_lt_one.trans hx) (minor hc h).2.2
  have hh := h.logs hc
  have hz := hh.1.trans hh.2.1
  have hl := zero_lt_one.trans_le hh.1
  have hlo : (edge N:ℝ)/(2*log N) ≤ (edge N).primesLE.card :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by have := log_pos hx;positivity)
      (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ)≤2))).trans hp'
  have hw : (levelZ N:ℝ)^20 ≤ (edge N:ℝ)/log N := by
    rw [edge,Nat.cast_pow,pow_succ,le_div_iff₀ hl]
    exact mul_le_mul_of_nonneg_left hh.2.1 (by positivity)
  have h₀ : (256:ℝ)*(levelZ N:ℝ)^19 ≤ (levelZ N:ℝ)^20 := by
    rw [pow_succ' _ 19]
    exact mul_le_mul_of_nonneg_right (by linarith only [hh.2.2]) (by positivity)
  have h₂ := ((Nat.floor_le (sqrt_nonneg _)).trans (h.root hc).2).trans
    (pow_le_pow_right₀ hz (by decide : (17:ℕ) ≤ 19))
  have h₃ : ((cap C N:ℝ)+1) ≤ 2*(levelZ N:ℝ)^18 := by
    have hu : (cap C N:ℝ) ≤ (levelZ N:ℝ)^18 := (Nat.floor_le
      (zero_le_one.trans (h.test hc).1)).trans (h.test hc).2
    linarith only [hu,one_le_pow₀ hz (n:=18)]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) (levelZ N))
  have h₅ := hi he r hr
  rw [show (edge N:ℝ)/(16*log N) = (edge N:ℝ)/log N/16 by ring] at h₅
  rw [show (edge N:ℝ)/(2*log N) = (edge N:ℝ)/log N/2 by ring] at hlo
  apply Nat.cast_lt (α:=ℝ) |>.mp
  push_cast
  linarith only [hlo,hw,h₀,h₂,h₃,h₄,h₅,pow_le_pow_right₀ hz (by decide : (8:ℕ) ≤ 19),
    pow_le_pow_right₀ hz (by decide : (18:ℕ) ≤ 19),one_le_pow₀ hz (n:=19)]

end
end AnchorRoom
