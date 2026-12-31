import GoldbachRarePowers

/-!
# Every admissible target has a large linear shortfall
-/

namespace RareCut
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve PairedBound PairedAsymptotic
open scoped Classical Topology
noncomputable section

open RarePowers

theorem slow (a : ℕ) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, K * (log N)^a ≤ sqrt N := by
  have h := (isLittleO_log_rpow_rpow_atTop (a:ℝ)
    (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
  have hu := (tendsto_const_nhds (x:=K)).mul h
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (hu.eventually (gt_mem_nhds (by simp : K * 0 < 1))),
    eventually_gt_atTop 0] with N hh hn
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  change K * ((log N)^(a:ℝ) / (N:ℝ)^(1/2:ℝ)) < 1 at hh
  rw [Real.rpow_natCast,← Real.sqrt_eq_rpow,← mul_div_assoc,
    div_lt_one (Real.sqrt_pos.mpr hp)] at hh
  exact hh.le

theorem powers : ∀ᶠ N : ℕ in atTop,
    2 * (Chebyshev.psi N - Chebyshev.theta N) * log N ≤ N/8 := by
  obtain ⟨K,hk⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  filter_upwards [slow 1 (16*K)] with N h
  rw [pow_one] at h
  have hs := mul_le_mul_of_nonneg_right h (sqrt_nonneg N)
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at hs
  linarith only [hs,mul_le_mul_of_nonneg_right (hk N) (log_natCast_nonneg N)]

theorem low :
    ∀ᶠ N : ℕ in atTop, weak N → weighted N ≤ N / 4 := by
  filter_upwards [powers] with N hp
  intro h
  linarith only [hp,h.2,RarePowers.upper N]

theorem gap {S : ℕ → ℝ} (hs : ∀ N, Even N → 2 ≤ N → 1 ≤ S N) :
    ∀ᶠ N : ℕ in atTop, weak N →
      (N:ℝ)/4 ≤ |weighted N - S N * ((N-1:ℕ):ℝ)| := by
  filter_upwards [low,eventually_ge_atTop 2] with N hl hn
  intro h
  have h₁ : (2:ℝ) ≤ N := by exact_mod_cast hn
  have h₂ := le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) (N-1)) (hs _ h.1 hn)
  apply le_trans _ (neg_le_abs _)
  rw [Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one] at h₂ ⊢
  linarith only [hl h,h₁,h₂]

theorem restriction {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, PairFrequency.admissible C N → weak N := by
  filter_upwards [PairFrequency.large_n ExplicitCertificates.certificates hc
    (show (0:ℝ)<1/8 by norm_num),eventually_gt_atTop 1] with N h hn
  intro ha
  have hp := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
  rw [PairFrequency.count,ite_eq_left ha, le_div_iff₀ (by positivity)] at h
  exact ⟨ha.1,by linarith only [h]⟩

end
end RareCut
