import GoldbachSmoothList

/-!
# A single varying test exponent, potentially tending to zero
-/

namespace MovingExponent
open Finset Filter Real TwistLevels TwistStats PairedBound PairedAsymptotic
  CharacterTransfer SwapAveraging SemiprimeReduction MaskCapacity FineScale
  LaneBound MarkedSwap FixedCapacity Pinpoint ListThreshold TagBound
  SmoothTransfer SmoothWindow TwistBoost RoundTests
open scoped Classical
noncomputable section

def grows (C : ℕ → ℝ) : Prop :=
  Tendsto (fun N => C N * √(ell N)) atTop atTop

def H (M : ℝ) (N : ℕ) := root N * exp ((7*√M+1)*√(ell N))

theorem roots : Tendsto (fun N => √(ell N)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp grow₂

theorem size (M : ℝ) {C : ℕ → ℝ} (h : grows C) :
    ∀ᶠ N : ℕ in atTop, root N/100 ≤ H M N ∧ 21*H M N ≤ tolerance (C N) N ∧
      6*8589934592*H M N ≤ MaskCapacity.base N := by
  unfold grows at h
  filter_upwards [h.eventually (eventually_ge_atTop (7*√M+2)),
    roots.eventually (eventually_ge_atTop (14*√M+21)),
    grow₂.eventually (eventually_ge_atTop 1),grow.eventually (eventually_ge_atTop 1),
    SmoothTransfer.background (by norm_num : (0:ℝ)<1) 1] with N hC hs he hl hb
  change 7*√M+2 ≤ C N * √(ell N) at hC
  change 14*√M+21 ≤ √(ell N) at hs
  have hr : 0 ≤ root N := Real.sqrt_nonneg _
  have hp : 0 < L N := by linarith
  have hx := Real.mul_self_sqrt (show 0 ≤ ell N by linarith)
  have ha : 1 ≤ exp ((7*√M+1)*√(ell N)) := one_le_exp (by positivity)
  refine ⟨?_,?_,?_⟩
  · unfold H
    linarith only [hr,le_mul_of_one_le_right hr ha]
  · have ht : 21 ≤ exp (√(ell N)) := by linarith [add_one_le_exp (√(ell N)),sqrt_nonneg M]
    have hi : (7*√M+1)*√(ell N)+√(ell N) ≤ ell N * C N := by
      linarith only [mul_le_mul_of_nonneg_right hC (sqrt_nonneg (ell N)),congrArg (C N * ·) hx]
    have hv := (mul_le_mul_of_nonneg_left ht (exp_pos ((7*√M+1)*√(ell N))).le).trans
      (by rw [← exp_add]; exact exp_le_exp.mpr hi : _ ≤ exp (ell N*C N))
    change 21*H M N ≤ root N * L N ^ C N
    rw [rpow_def_of_pos hp]
    unfold H
    change 21*(root N * _) ≤ root N*exp (ell N*C N)
    linarith only [mul_le_mul_of_nonneg_left hv hr]
  have hh : (7*√M+1) ≤ √(ell N)/2 := by
    have : 0 ≤ √M := sqrt_nonneg _
    linarith
  have hv : (7*√M+1)*√(ell N) ≤ log (L N)*slack 1 := by
    change _ ≤ ell N*slack 1
    rw [show slack 1 = 1/2 by norm_num [slack]]
    linarith only [mul_le_mul_of_nonneg_right hh (sqrt_nonneg (ell N)),hx]
  have hu : H M N ≤ target N 1 := by
    unfold H target
    rw [rpow_def_of_pos hp]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hv) hr
  exact (mul_le_mul_of_nonneg_left hu (by norm_num)).trans hb.2.2.2.1

theorem boost {M : ℝ} (hM : 1 ≤ M) {N t : ℕ} (ht : (4:ℝ)^t ≤ M*ell N) :
    cost t ≤ exp (7*√M*√(ell N)) := by
  have hm : 0 ≤ M := by linarith
  have hb : ((2^t:ℕ):ℝ)^2 = 4^t := by
    rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,mul_comm t,pow_mul]
    norm_num
  have hx : ((2^t:ℕ):ℝ) ≤ √M*√(ell N) := by
    rw [← sqrt_mul hm]
    exact Real.le_sqrt_of_sq_le (hb.le.trans ht)
  refine (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 8)).trans ?_
  rw [← Real.log_le_log_iff (by positivity) (by positivity),log_pow,log_exp]
  linarith only [hx,mul_le_mul_of_nonneg_left
    (show log 8 ≤ 7 by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)])
    (Nat.cast_nonneg (α:=ℝ) (2^t))]

theorem budget {M : ℝ} (hM : 1 ≤ M) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℕ, (4:ℝ)^t ≤ M*ell N →
      cost t * (2*SmoothStock.budget N K) ≤ H M N := by
  let B := 2*(2048+K^2)
  filter_upwards [roots.eventually (eventually_ge_atTop (6*B)),
    grow₂.eventually (eventually_ge_atTop 1)] with N hg he
  change 6*B ≤ √(ell N) at hg
  intro t ht
  have he' : 0 < ell N := by linarith
  have ht' : B*ell N ≤ exp (√(ell N)) := by
    have hh := Real.pow_div_factorial_le_exp (√(ell N)) (sqrt_nonneg _) 3
    rw [pow_succ,Real.sq_sqrt he'.le] at hh
    norm_num [Nat.factorial] at hh
    linarith only [hh,mul_le_mul_of_nonneg_right hg he'.le]
  have hr : 0 ≤ root N := Real.sqrt_nonneg _
  have hb : 0 < B := by unfold B; positivity
  have h := mul_le_mul (boost hM ht) ht' (by positivity) (by positivity)
  unfold H SmoothStock.budget SmoothStock.rate
  rw [add_mul (7*√M),one_mul,exp_add]
  unfold B at h
  linarith only [mul_le_mul_of_nonneg_left h hr]

end
end MovingExponent
