import GoldbachBeaconSpread

/-!
# Short intervals for replacing composite cofactors
-/

namespace AnchorScale
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open MarkedUniform ExplicitCertificates FanScale

def small (N : ℕ) := levelZ N ^ 10
def edge (N : ℕ) := levelZ N ^ 21

structure Ready (C : ℝ) (N : ℕ) : Prop where
  nat : 1 < N
  big : 512 ≤ log N
  low : (levelZ N:ℝ)^32 ≤ N
  high : (N:ℝ) ≤ (levelZ N:ℝ)^33
  logbound : (log N)^(C+5) ≤ levelZ N

variable {C : ℝ} {N : ℕ}

theorem ready (hc : 0 ≤ C) : ∀ᶠ N : ℕ in atTop, Ready C N := by
  let a := ⌈C+6⌉₊
  have ha : C+6 ≤ (a:ℝ) := Nat.le_ceil _
  have ha' : 1 ≤ a := by exact_mod_cast (show (1:ℝ) ≤ a by linarith)
  have hx : Tendsto (fun N : ℕ => exp (log N / 512)) atTop atTop :=
    tendsto_exp_atTop.comp (TwistLevels.grow.atTop_div_const (by norm_num : (0:ℝ) < 512))
  filter_upwards [eventually_gt_atTop 1,hx.eventually (eventually_ge_atTop 2),
    TwistLevels.grow.eventually (eventually_ge_atTop 20000),
    BeaconLevels.levels ha'] with N hn hX hl hu
  change 20000 ≤ log N at hl
  have hL : 1 ≤ log N := by linarith
  have ht := (PrimeBand.log_floor hX).1
  rw [Real.log_exp] at ht
  change log N/512-1 ≤ log (cutoff N) at ht
  have hp : 1 < cutoff N := hu.1.1.trans_le hu.2.1
  refine ⟨hn,by linarith,?_,?_,?_⟩
  · have hv := ExplicitCertificates.level hn.le
    have hh := pow_le_pow_left₀ (by positivity) hv 2
    rw [Real.sq_sqrt (Nat.cast_nonneg _),Nat.cast_pow,← pow_mul,← pow_mul] at hh
    exact hh
  · apply Real.log_le_log_iff (by positivity) (by unfold levelZ;positivity) |>.mp
    rw [Real.log_pow,levelZ,Nat.cast_pow,Real.log_pow]
    norm_num
    linarith only [ht,hl]
  have h : (log N)^(C+5) + 1 ≤ (log N)^a := by
    rw [← Real.rpow_natCast]
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hL ha)
    rw [show C+6 = C+5+1 by ring,Real.rpow_add_one (zero_lt_one.trans_le hL).ne']
    have hb := Real.one_le_rpow hL (show 0 ≤ C+5 by linarith)
    nlinarith only [hb,hl]
  have hw : (log N)^a < (BeaconLevels.limit a N:ℝ)+1 := Nat.lt_floor_add_one _
  exact (le_of_add_le_add_right (h.trans hw.le)).trans (Nat.cast_le.mpr
    (hu.2.1.trans (le_self_pow₀ hp.le (by decide : (16:ℕ) ≠ 0))))

theorem Ready.logs (h : Ready C N) (hc : 0 ≤ C) :
    1 ≤ log N ∧ log N ≤ levelZ N ∧ (512:ℝ) ≤ levelZ N := by
  have hl : 1 ≤ log N := by linarith only [h.big]
  have hb : log N ≤ levelZ N := (Real.self_le_rpow_of_one_le hl
    (show 1 ≤ C+5 by linarith)).trans h.logbound
  exact ⟨hl,hb,h.big.trans hb⟩

theorem Ready.root (h : Ready C N) (hc : 0 ≤ C) :
    (levelZ N:ℝ)^16 ≤ sqrt N ∧ sqrt N ≤ (levelZ N:ℝ)^17 := by
  have hz := (h.logs hc).1.trans (h.logs hc).2.1
  exact ⟨Real.le_sqrt_of_sq_le (by rw [← pow_mul];exact h.low),
    Real.sqrt_le_iff.mpr ⟨by positivity,by
      rw [← pow_mul];exact h.high.trans (pow_le_pow_right₀ hz (by decide))⟩⟩

theorem Ready.test (h : Ready C N) (hc : 0 ≤ C) :
    1 ≤ tolerance C N ∧ tolerance C N ≤ (levelZ N:ℝ)^18 := by
  have hl := (h.logs hc).1
  have ht : 1 ≤ sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast h.nat.le)
  refine ⟨one_le_mul_of_one_le_of_one_le ht (Real.one_le_rpow hl hc),?_⟩
  rw [tolerance,pow_succ]
  exact mul_le_mul (h.root hc).2
    ((Real.rpow_le_rpow_of_exponent_le hl (by linarith : C ≤ C+5)).trans h.logbound)
    (by positivity) (by positivity)

end
end AnchorScale
