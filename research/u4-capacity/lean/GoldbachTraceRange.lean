import GoldbachTraceConductors
import GoldbachRareCut

/-!
# Conductors in the remaining range exceed every fixed sublinear power
-/

namespace TraceRange
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ArithmeticFunction.vonMangoldt ComplexConjugate
noncomputable section

open DivisorMoments TraceConductors

theorem savings (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, (tau N * (log N)^8)^k ≤ N := by
  let r := (2^(k*2):ℕ)-1
  let b := 2*r + 8*(k*2)
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [RareCut.slow b 1,hg.eventually (eventually_ge_atTop 2),
    eventually_ge_atTop 1] with N h hl hn
  change 2 ≤ log N at hl
  have hp := Real.log_natCast_nonneg N
  rw [one_mul] at h
  have ha : (log N)^b ≤ N := h.trans (Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hn)))
  have hu := (single_le_sum (s:=Icc 1 N) (f:=fun n => tau n ^ (k*2))
    (fun n _ => pow_nonneg (tau_pos n) _) (mem_Icc.mpr ⟨hn,le_rfl⟩)).trans (moment_bound (k*2) N hn)
  have ht : (1 + log N)^r ≤ log N ^ (2*r) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by linarith) (by nlinarith) _
  apply le_of_sq_le_sq _ (Nat.cast_nonneg (α:=ℝ) N)
  rw [← pow_mul,mul_pow,← pow_mul,sq (N:ℝ)]
  refine (mul_le_mul_of_nonneg_right hu (by positivity)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [show b = 2*r+8*(k*2) from rfl,pow_add] at ha
  exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans ha

theorem large (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), ∀ χ ∈ high N, N^k < χ.conductor^(k+1) := by
  filter_upwards [savings (2*(k+1)),eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 1)] with N h hn hl
  intro hz χ hχ
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have hτ : 0 < tau N := Nat.cast_pos.mpr
    (card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr (NeZero.ne N)⟩)
  have ht : (N:ℝ) < χ.conductor * (tau N * (log N)^8)^2 := by
    have hx := mul_lt_mul_of_pos_right (TraceConductors.member.mp hχ).2 hτ
    refine ((TraceConductors.phi N).trans_lt hx).trans_le ?_
    have ht' := mul_le_mul_of_nonneg_left
      (one_le_pow₀ (show 1 ≤ log N from hl) (n:=8))
      (by positivity : (0:ℝ) ≤ χ.conductor * tau N * (log N)^8 * tau N)
    linarith only [ht']
  rw [pow_mul] at h
  have hh := pow_lt_pow_left₀ ht hp.le (by omega : k+1 ≠ 0)
  rw [mul_pow,pow_succ (N:ℝ)] at hh
  have he := hh.trans_le (mul_le_mul_of_nonneg_left h (by positivity))
  exact_mod_cast lt_of_mul_lt_mul_right he hp.le

theorem above_root :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), ∀ χ ∈ high N, √N < χ.conductor := by
  filter_upwards [large 1] with N h
  intro hz χ hχ
  rw [Real.sqrt_lt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  have hh := h hz χ hχ
  rw [pow_one] at hh
  exact_mod_cast hh

end
end TraceRange
