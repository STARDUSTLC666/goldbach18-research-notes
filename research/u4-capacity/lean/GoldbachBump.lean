import GoldbachNearTwo
import GoldbachNearOne
import Conjectures.Goldbach.GmSmoothedExplicitFormula

/-!
# A fixed window in logarithmic coordinates and a movable height cutoff
-/

namespace SmoothWindow
open Finset Filter Real GoldbachR581 TwistLevels
open LixiangAnalyticNumberTheory.DirichletLFunctions
  LixiangAnalyticNumberTheory.PrimeDistribution
open scoped ContDiff
open scoped Classical
noncomputable section

def kernel (s : ℝ) :=
  Real.smoothTransition (exp s - 1) * Real.smoothTransition (32 - exp s)

def shift (x s : ℝ) := kernel (s - log x)

theorem smooth : ContDiff ℝ ∞ kernel :=
  (Real.smoothTransition.contDiff.comp (Real.contDiff_exp.sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub Real.contDiff_exp))

theorem translated (x : ℝ) : ContDiff ℝ ∞ (shift x) :=
  smooth.comp (contDiff_id.sub contDiff_const)

theorem bounds (s : ℝ) : kernel s ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
      (Real.smoothTransition.le_one _)⟩

theorem inside {s : ℝ} (h : kernel s ≠ 0) : 1 < exp s ∧ exp s < 32 := by
  constructor
  · by_contra! he
    exact h (by rw [kernel,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr he),zero_mul])
  by_contra! he
  exact h (by rw [kernel,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr he),mul_zero])

theorem tight : tsupport kernel ⊆ Set.Icc 0 (log 32) := by
  refine isClosed_Icc.closure_subset_iff.mpr ?_
  intro s h
  have hh := inside (s:=s) h
  exact ⟨by simpa using (log_nonneg hh.1.le),
    by simpa using (log_le_log (exp_pos _) hh.2.le)⟩

theorem interval (x : ℝ) : tsupport (shift x) ⊆ Set.Icc (log x) (log x + log 32) := by
  refine isClosed_Icc.closure_subset_iff.mpr ?_
  intro s h
  obtain ⟨h₁,h₂⟩ := tight (a:=s-log x) (subset_closure h)
  exact ⟨by linarith,by linarith⟩

theorem contributes {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : shift x (log y) ≠ 0) :
    x < y ∧ y < 32*x := by
  have hh := inside (s:=log y - log x) h
  rw [exp_sub,exp_log hy,exp_log hx] at hh
  exact ⟨(one_lt_div hx).mp hh.1,(div_lt_iff₀ hx).mp hh.2⟩

theorem plateau {x y : ℝ} (hx : 0 < x) (hl : 2*x ≤ y) (hu : y ≤ 30*x) :
    shift x (log y) = 1 := by
  rw [shift,kernel,exp_sub,exp_log (by linarith : 0 < y),exp_log hx,
    Real.smoothTransition.one_of_one_le (by linarith [(le_div_iff₀ hx).mpr hl] : 1 ≤ y/x-1),
    Real.smoothTransition.one_of_one_le (by linarith [(div_le_iff₀ hx).mpr hu] : 1 ≤ 32-y/x),
    one_mul]

theorem transform (x : ℝ) (z : ℂ) : ‖laplaceTransform (shift x) z‖ =
    exp (z.re * log x) * ‖laplaceTransform kernel z‖ := by
  have h : laplaceTransform (shift x) z =
      Complex.exp (z*(log x:ℂ)) * laplaceTransform kernel z := by
    unfold laplaceTransform
    rw [← MeasureTheory.integral_const_mul,← MeasureTheory.integral_add_right_eq_self
      (fun s : ℝ => (shift x s : ℂ)*Complex.exp (z*(s:ℂ))) (log x)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    simp only [shift,add_sub_cancel_right,Complex.ofReal_add,mul_add,Complex.exp_add]
    ring
  rw [h,norm_mul,Complex.norm_exp]
  simp

theorem decay (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.re ≤ 1 →
    (1 + |z.im| ^ k) * ‖laplaceTransform kernel z‖ ≤ C := by
  let B := (∫ s : ℝ, ‖kernel s‖) + ∫ s : ℝ, ‖iteratedDeriv k kernel s‖
  refine ⟨|B| *exp (log 32)+1,by positivity,fun z hz => ?_⟩
  have hm : max (z.re*0) (z.re*log 32) ≤ log 32 := by
    have hn : 0 ≤ log 32 := log_nonneg (by norm_num)
    exact max_le (by simpa using hn) (mul_le_of_le_one_left hn hz)
  exact (laplaceTransform_contour_bound smooth tight k z).trans
    ((mul_le_mul (le_abs_self B) (exp_le_exp.mpr hm) (exp_pos _).le (abs_nonneg _)).trans
      (le_add_of_nonneg_right zero_le_one))

def Far (N k : ℕ) (U : ℕ → Prop) : Prop :=
  ∃ q : ℕ, ∃ _ : NeZero q, 3 ≤ q ∧ U q ∧ ∃ χ : DirichletCharacter ℂ q,
    χ.IsPrimitive ∧ χ ≠ 1 ∧ ∃ z : ℂ, χ.LFunction z = 0 ∧
    1/2 < z.re ∧ z.re < 1 ∧ |z.im|^k ≤ root N

theorem excludes (hz : PsiWindow.PrimitiveLine) (N k : ℕ) (U : ℕ → Prop) :
    ¬ Far N k U := by
  rintro ⟨q,_,_,_,χ,hp,hχ,z,hz',hl,hu,_⟩
  exact hl.ne' (hz χ hp hχ hz' (by linarith) hu)

end
end SmoothWindow
