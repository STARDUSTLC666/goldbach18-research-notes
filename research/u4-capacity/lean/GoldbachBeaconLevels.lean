import GoldbachBeaconBound

/-!
# Logarithmic moduli and the corresponding detection threshold
-/

namespace BeaconLevels
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open BeaconBound FanScale ExplicitCertificates

def limit (a N : ℕ) := ⌊(log N)^a⌋₊
def threshold (a N : ℕ) := (N:ℝ)/(log N)^(a*32+4)

theorem levels {a : ℕ} (ha : 1 ≤ a) :
    ∀ᶠ N : ℕ in atTop, BeaconMass.ready (limit a N) ∧ limit a N ≤ cutoff N ∧
      a*log (log N) ≤ 2 * log (limit a N) ∧
      (limit a N:ℝ)^32 ≤ (log N)^(a*32) ∧ (log N)^(a*32) ≤ sqrt N ∧
      (limit a N:ℝ)^32 * threshold a N ≤ err N := by
  have hg : Tendsto (fun N : ℕ => (log N)^a) atTop atTop :=
    (tendsto_pow_atTop (by omega : a ≠ 0)).comp TwistLevels.grow
  have hu : Tendsto (limit a) atTop atTop := tendsto_nat_floor_atTop.comp hg
  filter_upwards [hu.eventually BeaconMass.eventual,hg.eventually (eventually_ge_atTop 2),
    RareCut.slow (a*512) 1,RareCut.slow (a*32) 1,ProfileSquares.asymptotics]
    with N hr h₂ hx hq hn
  have hl := zero_lt_one.trans_le hn.2.1
  have hp := hn.1
  have ht := (PrimeBand.log_floor h₂).1
  change log (log N ^ a) - 1 ≤ log (limit a N) at ht
  rw [Real.log_pow] at ht
  rw [one_mul] at hx hq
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

theorem high (C : ℝ) (a : ℕ) :
    ∀ᶠ N : ℕ in atTop, tolerance C N < threshold a N := by
  filter_upwards [RareCut.slow (⌈C⌉₊+(a*32+4)) 2,ProfileSquares.asymptotics] with N h hn
  have ht := hn.2.1
  have hl := zero_lt_one.trans_le ht
  have hp := hn.1
  have hu := Real.rpow_le_rpow_of_exponent_le ht (Nat.le_ceil C)
  rw [Real.rpow_natCast] at hu
  rw [pow_add] at h
  have hs : 0 < sqrt (N:ℝ) := by positivity
  have hd := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (log N)^(a*32+4))
  have hx : log N ^ C * log N ^ (a*32+4) < sqrt N := by linarith only [h,hs,hd]
  rw [threshold,lt_div_iff₀ (by positivity),tolerance,mul_assoc]
  exact (mul_lt_mul_of_pos_left hx hs).trans_eq (Real.mul_self_sqrt (by positivity))

theorem remainder (a : ℕ) :
    ∀ᶠ N : ℕ in atTop, 22*a*err N ≤ BeaconBound.ratio N * J N := by
  filter_upwards [TwistLevels.grow.eventually (eventually_ge_atTop (22*(a:ℝ))),
    ProfileSquares.asymptotics] with N h hn
  have hl := zero_lt_one.trans_le hn.2.1
  have hp := hn.1
  change 22*(a:ℝ) ≤ log N at h
  refine le_trans ?_ (le_mul_of_one_le_left (FanScale.positive hp hn.2.1).le
    (UniformPairs.factor_one N))
  rw [err,J]
  field_simp
  exact h.trans (le_self_pow₀ hn.2.1 (by decide))

end
end BeaconLevels
