import GoldbachTraceMangoldt

/-!
# Uniform loss in the weighted reflected sum for every admissible target
-/

namespace TraceScale
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ArithmeticFunction.vonMangoldt ComplexConjugate
noncomputable section

open TraceMangoldt TraceReflection

def unit (N : ℕ) := (N:ℝ) * (log (log N))^2 / log N
def budget (N : ℕ) := N * unit N

theorem rescale {N : ℕ} (hl : 0 < log N) :
    scale N * (log N)^2 = unit N := by
  rw [scale,unit]
  field_simp

theorem lower {N : ℕ} (hl : 1 ≤ log N) (he : 1 ≤ log (log N)) :
    (N:ℝ)/log N ≤ unit N ∧ (N:ℝ)^2 / (log N)^2 ≤ budget N := by
  have hp := zero_lt_one.trans_le hl
  have h : (N:ℝ)/log N ≤ unit N :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ he)) hp.le
  refine ⟨h,?_⟩
  rw [budget,sq (N:ℝ),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp
    (le_self_pow₀ hl (by decide : 2 ≠ 0))).trans h) (Nat.cast_nonneg _)

theorem tiny {δ : ℝ} (hd : 0 < δ) : ∀ᶠ N : ℕ in atTop, budget N ≤ δ * N^2 := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht : Tendsto (fun N : ℕ => (log (log N))^2 / log N) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero.comp hg
  filter_upwards [ht.eventually (gt_mem_nhds hd)] with N h
  exact le_trans (le_of_eq (by unfold budget unit; ring))
    (mul_le_mul_of_nonneg_right h.le (sq_nonneg (N:ℝ)))

theorem main_lower {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (1-δ)*(N:ℝ) ≤ TraceMangoldt.main N := by
  have hh := Chebyshev.tendsto_theta_div_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have he : 0 < δ/2 := by positivity
  filter_upwards [hh.eventually (lt_mem_nhds (by linarith : 1-δ/2 < 1)),
    RareCut.slow 1 (δ/2)⁻¹,eventually_ge_atTop 1] with N h ht hn
  change 1-δ/2 < Chebyshev.theta N / N at h
  rw [Chebyshev.theta_eq_sum_primesLE_log] at h
  have hp : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hw := (lt_div_iff₀ (zero_lt_one.trans_le hp)).mp h
  change (1-δ/2)*N < PrimeWindow.theta N at hw
  rw [pow_one,inv_mul_le_iff₀ he] at ht
  have hv := ht.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (Or.inr hp)) he.le)
  linarith only [hv,hw,base_lower hn]

theorem prime_powers : ∀ᶠ N : ℕ in atTop,
    2*(Chebyshev.psi N - Chebyshev.theta N)*log N ≤ (N:ℝ)/log N := by
  obtain ⟨K,hh⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  filter_upwards [RareCut.slow 2 (2*K),eventually_gt_atTop 1] with N h hn
  have hl := log_pos (show (1:ℝ) < N by exact_mod_cast hn)
  have ht := mul_le_mul_of_nonneg_right h (sqrt_nonneg N)
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at ht
  rw [le_div_iff₀ hl]
  linarith only [ht,mul_le_mul_of_nonneg_right (hh N) (sq_nonneg (log N))]

theorem loss {C : ℝ} (hc : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, PairFrequency.admissible C N →
      (N.totient:ℝ) * joint N ≤ B * budget N := by
  obtain ⟨A,ha,hu⟩ := ExplicitCertificates.representation_estimate hc
  refine ⟨A+1,by positivity,?_⟩
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hu,prime_powers,hg.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp hg).eventually (eventually_ge_atTop 1)] with N h hp hl he
  rintro ⟨hn,D,T,hs,ht⟩
  have ha' := mul_le_mul_of_nonneg_right (h hn D T hs ht) (sq_nonneg (log N))
  rw [mul_assoc,rescale (zero_lt_one.trans_le (show 1 ≤ log N from hl))] at ha'
  have hr : joint N ≤ (A+1) * unit N := by
    linarith only [(joint_bounds N).2,RarePowers.upper N,ha',hp,
      (lower (N:=N) hl he).1]
  rw [budget,mul_left_comm (A+1)]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le N))
    (joint_bounds N).1).trans (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _))

end
end TraceScale
