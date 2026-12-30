import GoldbachFocus

/-!
# Height of the multiplication tree and number of relevant conductors
-/

namespace Focus
open Finset Filter Real TwistLevels TwistStats
open scoped Classical
noncomputable section

def depth (N : ℕ) (M : ℝ) := ⌊√(M*ell N)⌋₊
def conductors (N : ℕ) (M : ℝ) (P : Finset ℕ) := levels N P (depth N M)

theorem fits {N t : ℕ} {M : ℝ} (ht : (4:ℝ)^t ≤ M*ell N) :
    2^t ≤ depth N M := by
  apply Nat.le_floor
  apply (Real.le_sqrt (by positivity) ((by positivity : 0 ≤ (4:ℝ)^t).trans ht)).mpr
  push_cast
  rw [← pow_mul,mul_comm t,pow_mul]
  norm_num
  exact ht

theorem short (M : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ P : Finset ℕ, (P.card:ℝ) ≤ M*ell N →
      ((conductors N M P).card:ℝ) ≤ root N * L N^δ := by
  filter_upwards [grow₂.eventually (powers 1 (2*√M/δ)),
    grow₂.eventually (eventually_ge_atTop (M+1)),grow₂.eventually (eventually_ge_atTop 1),
    grow.eventually (eventually_gt_atTop 0)] with N h hu he hl
  intro P hm
  have hme : 0 ≤ M*ell N := (Nat.cast_nonneg _).trans hm
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_left hme (by linarith : 0 < ell N)
  have he' : 0 < ell N := by linarith
  refine (size N P (depth N M)).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have hx : log (P.card + 1:ℝ) ≤ 2*log (ell N) := by
    have hh := Real.log_le_log (by positivity : 0 < P.card + (1:ℝ))
      (show P.card + (1:ℝ) ≤ ell N ^ 2 by nlinarith)
    rw [log_pow] at hh
    simpa using hh
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ hδ] at h
  rw [← Real.log_le_log_iff (by positivity) (by positivity),log_pow,log_rpow hl]
  refine (mul_le_mul (Nat.floor_le (Real.sqrt_nonneg (M*ell N))) hx
    (log_nonneg (by simp)) (by positivity)).trans ?_
  rw [sqrt_mul hM]
  change _ ≤ δ * ell N
  have hh := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (ell N))
  rw [show √(ell N)*δ*√(ell N) = δ*ell N by
    rw [mul_right_comm,Real.mul_self_sqrt he'.le,mul_comm]] at hh
  linarith only [hh]

theorem width (M : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ P : Finset ℕ, band N (L N) P →
      ∀ q ∈ conductors N M P,
        (q:ℝ) ≤ root N * exp (2 * ell N * √(M*ell N)) ∧ (q:ℝ) ≤ N := by
  filter_upwards [grow.eventually (eventually_ge_atTop 32),logpower 2 4,
    grow₂.eventually (eventually_ge_atTop M),grow₂.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0] with N hl hh hm he hn
  intro P hP q hq
  have hl' : 0 < L N := by linarith
  have he' : 0 < ell N := by linarith
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hd : log (32*L N) ≤ 2*ell N := by
    have h := log_le_log (by positivity : 0 < 32*L N) (by nlinarith : 32*L N ≤ L N^2)
    rw [log_pow] at h
    simpa [ell] using h
  have hpow : (32*L N)^(depth N M) ≤ exp (2*ell N*√(M*ell N)) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_exp,mul_comm (2*ell N)]
    exact mul_le_mul (Nat.floor_le (Real.sqrt_nonneg _)) hd (log_nonneg (by linarith))
      (Real.sqrt_nonneg _)
  have hq' := (max_level hP (by linarith) (depth N M) q hq).trans
    (mul_le_mul_of_nonneg_left hpow (sqrt_nonneg _))
  refine ⟨hq',hq'.trans ?_⟩
  have hrt : √(M*ell N) ≤ ell N := sqrt_le_iff.mpr ⟨he'.le,by nlinarith⟩
  unfold root
  rw [← Real.log_le_log_iff (by positivity) hn',Real.log_mul (by positivity) (by positivity),
      Real.log_sqrt hn'.le,Real.log_exp]
  change L N / 2 + _ ≤ L N
  nlinarith only [hh,he',hrt]

end
end Focus
