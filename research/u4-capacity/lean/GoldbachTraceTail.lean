import GoldbachTraceScale
import GoldbachTraceConductors

/-!
# Removing small conductors only needs a bound at a single length
-/

namespace TraceTail
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ArithmeticFunction.vonMangoldt ComplexConjugate
noncomputable section

open TraceReflection TraceMangoldt TraceScale TraceConductors

variable {N : ℕ} [NeZero N]

def ceiling (N : ℕ) := √N * (log N)^3

def regular (N : ℕ) [NeZero N] : Prop :=
  ∀ χ ∈ low N, ‖PsiBlock.psi N χ‖ ≤ ceiling N

def bulk (N : ℕ) [NeZero N] := ∑ χ ∈ high N, score χ

def bias (N : ℕ) [NeZero N] := ∑ χ ∈ other N, score χ

omit [NeZero N] in
theorem size_eq (hn : 1 < N) (χ : DirichletCharacter ℂ N) :
    |score χ| = ‖PsiBlock.psi N χ‖^2 := by
  rw [score,signed,transform hn]
  split
  · exact abs_of_nonneg (sq_nonneg _)
  rw [abs_neg,abs_of_nonneg (sq_nonneg _)]

theorem square (N : ℕ) : ceiling N ^ 2 = N * (log N)^6 := by
  rw [ceiling,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),← pow_mul]

theorem small_phi (hn : 1 < N) (hr : regular N) :
    |bias N - bulk N| ≤ N.totient * (N:ℝ) / (log N)^2 := by
  have hl := log_pos (show (1:ℝ) < N by exact_mod_cast hn)
  have hu : low N ⊆ other N := filter_subset _ _
  have he : bulk N + ∑ χ ∈ low N, score χ = bias N := by
    unfold bulk high bias
    exact sum_sdiff hu
  rw [← he,add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => ceiling N ^ 2)
    (fun χ hχ => (size_eq hn χ).trans_le
      (pow_le_pow_left₀ (norm_nonneg _) (hr χ hχ) 2))).trans ?_)
  rw [sum_const,nsmul_eq_mul,square,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (TraceConductors.size_phi N) (Nat.cast_nonneg (α:=ℝ) N)]

theorem small (hn : 1 < N) (hr : regular N) :
    |bias N - bulk N| ≤ (N:ℝ)^2 / (log N)^2 := by
  rw [sq (N:ℝ)]
  exact (small_phi hn hr).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le _)) (Nat.cast_nonneg _))
    (sq_nonneg _))

theorem all_of_psi {K : ℝ} (hk : 0 < K) (h : PsiBlock.Estimate K) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), ∀ χ ∈ other N,
      ‖PsiBlock.psi N χ‖ ≤ ceiling N := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 4,hg.eventually (eventually_ge_atTop 1),
    hg.eventually (eventually_ge_atTop (9*K))] with N hn hl hh
  intro hz χ hχ
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ht := h (χ:=χ) (mem_erase.mp hχ).1 (show (4:ℝ) ≤ N by exact_mod_cast hn)
  rw [log_mul hp.ne' hp.ne'] at ht
  have hl' : 1 ≤ log N := hl
  have hv : 9*K ≤ log N := hh
  have h₁ : 0 < log N := by linarith
  refine ht.trans ?_
  calc
    _ ≤ K*√N*(3*log N)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
    _ ≤ _ := by
      unfold ceiling
      linarith only [mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ √N * (log N)^2)]

theorem regular_of_psi {K : ℝ} (hk : 0 < K) (h : PsiBlock.Estimate K) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), regular N := by
  filter_upwards [all_of_psi hk h] with N hh
  exact fun hz χ hχ => hh hz _ (mem_filter.mp hχ).1

end
end TraceTail
