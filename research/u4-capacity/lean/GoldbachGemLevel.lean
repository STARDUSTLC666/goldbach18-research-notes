import GoldbachGemRange

/-!
# The two moving cutoffs and the discrepancy margin
-/

namespace GemLevel
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open BeaconLevels BeaconBound ExplicitCertificates GemRange

variable {b C : ℝ}

theorem power (hb : 0 < b) (hc : 0 ≤ C) (d k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (log n)^(k+(level b C n*d)) < sqrt n := by
  filter_upwards [small hb hc (8*((d:ℝ)+1)) (by positivity),
    TwistLevels.logpower 1 (8*(k:ℝ)),ProfileSquares.asymptotics] with n ha hk hn
  change 8*(k:ℝ)*log (log n)^1 ≤ log n at hk
  rw [pow_one] at hk
  have hl := zero_lt_one.trans_le hn.2.1
  have hp := hn.1
  rw [← Real.log_lt_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_sqrt (by positivity)]
  push_cast
  have hv := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (level b C n)) (zero_le_one.trans hn.2.2.1)
  linarith only [ha,hk,hv,hl]

theorem high (hb : 0 < b) (hc : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, tolerance C n < threshold (level b C n) n := by
  filter_upwards [power hb hc 32 (⌈C⌉₊+4),ProfileSquares.asymptotics] with n h hn
  have ht := hn.2.1
  have hl := zero_lt_one.trans_le ht
  have hp := hn.1
  have hu := Real.rpow_le_rpow_of_exponent_le ht (Nat.le_ceil C)
  rw [Real.rpow_natCast] at hu
  let a := level b C n
  rw [show ⌈C⌉₊+4+level b C n*32 = ⌈C⌉₊+(a*32+4) by unfold a;omega,pow_add] at h
  have hs : 0 < sqrt (n:ℝ) := by positivity
  have hd := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (log n)^(a*32+4))
  rw [threshold,lt_div_iff₀ (by positivity),tolerance,mul_assoc]
  exact (mul_lt_mul_of_pos_left (hd.trans_lt h) hs).trans_eq (Real.mul_self_sqrt (by positivity))

theorem levels (hb : 0 < b) (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, let a := level b C N
    BeaconMass.ready (limit a N) ∧ limit a N ≤ cutoff N ∧
      a*log (log N) ≤ 2 * log (limit a N) ∧
      (limit a N:ℝ)^32 ≤ (log N)^(a*32) ∧ (log N)^(a*32) ≤ sqrt N ∧
      (limit a N:ℝ)^32 * threshold a N ≤ err N := by
  have hg : Tendsto (fun N : ℕ => (log N)^(level b C N)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ TwistLevels.grow
    filter_upwards [limits hb hc,ProfileSquares.asymptotics] with n h hn
    exact le_self_pow₀ hn.2.1 (by omega : level b C n ≠ 0)
  have hu : Tendsto (fun N : ℕ => limit (level b C N) N) atTop atTop :=
    tendsto_nat_floor_atTop.comp hg
  filter_upwards [hu.eventually BeaconMass.eventual,hg.eventually (eventually_ge_atTop 2),
    power hb hc 512 0,power hb hc 32 0,ProfileSquares.asymptotics]
    with N hr h₂ hx' hq' hn
  let a := level b C N
  simp only [zero_add] at hx' hq'
  have hx := hx'.le
  have hq := hq'.le
  have hl := zero_lt_one.trans_le hn.2.1
  have hp := hn.1
  have ht := (PrimeBand.log_floor h₂).1
  change log (log N ^ a) - 1 ≤ log (limit a N) at ht
  rw [Real.log_pow] at ht
  have hv : (limit a N:ℝ)^32 ≤ (log N)^(a*32) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) _
  refine ⟨hr,Nat.floor_mono ?_,by linarith only [ht,hr.2.1],hv,hq,?_⟩
  · apply le_of_pow_le_pow_left₀ (by decide : (512:ℕ) ≠ 0) (by positivity)
    rw [← pow_mul,← Real.exp_nat_mul,show (↑(512:ℕ):ℝ)*(log N/512)=log N by norm_num;ring,
      Real.exp_log (by positivity)]
    exact hx.trans (Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hp)))
  refine (mul_le_mul_of_nonneg_right hv
    (show 0 ≤ threshold a N by unfold threshold;positivity)).trans_eq ?_
  rw [threshold,err,pow_add]
  field_simp

end
end GemLevel
