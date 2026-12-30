import GoldbachBump

/-!
# Smoothing absorbs zeros above any fixed positive power of N
-/

namespace SmoothWindow
open Finset Filter Real GoldbachR581 TwistLevels
open LixiangAnalyticNumberTheory.DirichletLFunctions
  LixiangAnalyticNumberTheory.PrimeDistribution
open scoped ContDiff
open scoped Classical
noncomputable section

theorem envelope (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {N : ℕ} {x : ℝ}, 1 ≤ x → x ≤ N → ∀ z : ℂ, z.re < 1 →
      (|z.im|^k ≤ root N → z.re ≤ 1/2) →
      ∀ n : ℕ, (n:ℝ) ≤ |z.im| →
        ‖laplaceTransform (shift x) z‖ ≤ B*√x / ((n:ℝ)+1)^4 := by
  obtain ⟨C,hc,h⟩ := decay (4+k)
  refine ⟨16*C,by positivity,?_⟩
  intro N x hx hu z hz hs n hn
  have hx' : 0 < x := by linarith
  let t := |z.im|
  have ht : 0 ≤ t := abs_nonneg _
  have hh := h z hz.le
  change (1+t^(4+k))*_ ≤ C at hh
  rw [transform,le_div_iff₀ (by positivity)]
  have hl : exp (z.re*log x) ≤ x := by
    simpa [exp_log hx'] using exp_le_exp.mpr (mul_le_of_le_one_left (log_nonneg hx) hz.le)
  have low (h' : t^k ≤ root N) : exp (z.re*log x) ≤ √x := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hx',mul_comm (log x)]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hs h') (log_nonneg hx))
  have hz' : ((n:ℝ)+1)^4 * exp (z.re*log x) ≤ 16*√x*(1+t^(4+k)) := by
    rcases le_total t 1 with h₁|h₁
    · have h₂ : t^k ≤ root N := (pow_le_one₀ ht h₁).trans (one_le_sqrt.mpr (hx.trans hu))
      have h₃ : ((n:ℝ)+1)^4 ≤ 16 :=
        (pow_le_pow_left₀ (by positivity) (show (n:ℝ)+1 ≤ 2 by linarith) 4).trans_eq (by norm_num)
      exact (mul_le_mul h₃ (low h₂) (by positivity) (by norm_num)).trans
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
    have hm : exp (z.re*log x) ≤ √x*t^k := by
      rcases le_total (t^k) (root N) with hv|hv
      · exact (low hv).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h₁))
      exact hl.trans ((Real.mul_self_sqrt hx'.le).symm.le.trans
        (mul_le_mul_of_nonneg_left ((sqrt_le_sqrt hu).trans hv) (by positivity)))
    have h₂ : ((n:ℝ)+1)^4 ≤ 16*t^4 := by
      have hl' : (n:ℝ)+1 ≤ 2*t := by linarith
      simpa only [mul_pow,show (2:ℝ)^4=16 by norm_num] using pow_le_pow_left₀ (by positivity) hl' 4
    have h₃ := mul_le_mul h₂ hm (by positivity) (by positivity)
    rw [pow_add]
    linarith only [h₃,Real.sqrt_nonneg x]
  linarith only [mul_le_mul_of_nonneg_right hz' (norm_nonneg (laplaceTransform kernel z)),
    mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg x)]

variable {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d}

theorem multiplicity {z : ℂ} (hu : z.re < 1) :
    dirichletOrder χ z = (characterZeroMultiplicity χ z : ℤ) := by
  have ha : AnalyticAt ℂ χ.LFunction z :=
    analyticAt_dirichletL_of_regular_parameter (.inl (by intro h; simp [h] at hu))
  have hn := meromorphicOrderAt_dirichletL_ne_top χ z
  rw [ha.meromorphicOrderAt_eq] at hn
  have ht : analyticOrderAt χ.LFunction z ≠ ⊤ := by
    intro h
    simp [h] at hn
  simp only [characterZeroMultiplicity,dite_eq_left (NeZero.ne d)]
  apply WithTop.coe_injective
  rw [dirichletOrder_spec,ha.meromorphicOrderAt_eq,← Nat.cast_analyticOrderNatAt ht]
  simp

theorem active {W : ℂ → ℂ} {z : ℂ} (h : ‖dirichletCriticalZeroTerm χ W z‖ ≠ 0) :
    0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 ∧
      ‖dirichletCriticalZeroTerm χ W z‖ = (characterZeroMultiplicity χ z:ℝ)*‖W z‖ := by
  have hs : z.re ∈ Set.Ioo (0:ℝ) 1 := by
    by_contra h'
    simp [dirichletCriticalZeroTerm,h'] at h
  refine ⟨hs.1,hs.2,?_,?_⟩
  · by_contra hf
    have hh : analyticOrderNatAt χ.LFunction z = 0 := by
      rw [analyticOrderNatAt,analyticOrderAt_eq_zero.mpr (Or.inr hf)]
      rfl
    simp [dirichletCriticalZeroTerm,hs,multiplicity hs.2,characterZeroMultiplicity,
      NeZero.ne d,hh] at h
  simp only [dirichletCriticalZeroTerm,ite_eq_left hs,multiplicity hs.2,
    Int.cast_natCast,norm_mul,Complex.norm_natCast]

theorem slab {N : ℕ} (hl : 1 ≤ L N) (hd : (d:ℝ) ≤ N) (hχ : χ ≠ 1) (n : ℕ) :
    (∑ z ∈ characterStripZeros χ (n+1), (characterZeroMultiplicity χ z:ℝ)) ≤
      45*jensenUnitZeroDensityConst*L N*((n:ℝ)+1)^2 := by
  rw [sum_characterZeroMultiplicity_eq_zeroCountL]
  refine (zeroCountL_le_mul_log hχ (by positivity)).trans ?_
  have hj := jensenUnitZeroDensityConst_pos
  have hq : (1:ℝ) ≤ d := by exact_mod_cast NeZero.pos d
  have hn : 0 ≤ (n:ℝ) := by positivity
  have he : log ((d:ℝ)*((n+1)+3)) ≤ 5*L N*(n+1) := by
    rw [log_mul (by linarith) (by positivity)]
    have hv : log (d:ℝ) ≤ L N := log_le_log (by linarith) hd
    nlinarith [log_le_sub_one_of_pos (show (0:ℝ) < n+1+3 by positivity)]
  have h₁ : 0 ≤ log ((d:ℝ)*(n+1+3)) :=
    log_nonneg (one_le_mul_of_one_le_of_one_le hq (by linarith))
  have h₂ : 0 < L N := by linarith
  have hx := mul_le_mul (show (n:ℝ)+1+2 ≤ 3*(n+1) by linarith) he h₁ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hx hj.le]

end
end SmoothWindow
