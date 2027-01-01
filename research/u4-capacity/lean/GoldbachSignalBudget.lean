import GoldbachSignalProject
import GoldbachSignalLift
import GoldbachTraceRange

/-!
# Negligible energy at all tested conductors including the principal character
-/

namespace SignalBudget
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ArithmeticFunction.vonMangoldt ComplexConjugate
noncomputable section

open SignalProject DivisorMoments

variable {N : ℕ} [NeZero N]

def lowerSet (N : ℕ) [NeZero N] :=
  univ.filter fun χ : DirichletCharacter ℂ N => (χ.conductor:ℝ) ≤ √N

theorem size (N : ℕ) [NeZero N] : ((lowerSet N).card:ℝ) ≤ tau N * √N := by
  let S := lowerSet N
  have hc : S.card = ∑ d ∈ N.divisors, (S.filter fun χ => χ.conductor = d).card :=
    card_eq_sum_card_fiberwise (f:=fun χ : DirichletCharacter ℂ N => χ.conductor)
      (s:=S) (t:=N.divisors) (fun {χ} _ =>
        Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,NeZero.ne N⟩)
  have h (d : ℕ) (hd : d ∈ N.divisors) :
      ((S.filter fun χ => χ.conductor = d).card:ℝ) ≤ √N := by
    rcases eq_empty_or_nonempty (S.filter fun χ => χ.conductor = d) with he|⟨χ,hχ⟩
    · simp [he]
    obtain ⟨hi,hχ'⟩ := mem_filter.mp hχ
    have hh := (mem_filter.mp hi).2
    rw [hχ'] at hh
    exact (Nat.cast_le.mpr (TraceConductors.fiber S (Nat.mem_divisors.mp hd).1)).trans hh
  have hv := sum_le_sum h
  rw [← Nat.cast_sum,← hc,sum_const,nsmul_eq_mul] at hv
  exact hv

theorem room (k : ℕ) : ∀ᶠ N : ℕ in atTop,
    49 * (log N)^k * tau N^2 ≤ √N := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [TraceRange.savings 8,RareCut.slow (k*2) (49^2),
    hg.eventually (eventually_ge_atTop 1)] with N h ha hl
  change 1 ≤ log N at hl
  have ht := tau_pos N
  have hx : tau N ^ 4 ≤ √N := by
    apply le_of_sq_le_sq _ (sqrt_nonneg N)
    rw [← pow_mul,Real.sq_sqrt (Nat.cast_nonneg _)]
    exact (pow_le_pow_left₀ ht (le_mul_of_one_le_right ht (one_le_pow₀ hl)) 8).trans h
  apply le_of_sq_le_sq _ (sqrt_nonneg N)
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
  exact (mul_le_mul ha hx (by positivity) (by positivity)).trans_eq (by ring)

theorem energy {C : ℝ} (hc : 0 ≤ C) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      (∑ χ ∈ lowerSet N, ‖wave D A χ‖^2) * (log N)^k ≤ N.totient * (N:ℝ) := by
  let j := ⌈C⌉₊ + 1
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [room (j*2+k),hg.eventually (eventually_ge_atTop 1)] with N h hl
  intro hz D A hs ht
  change 1 ≤ log N at hl
  have htau : 0 < tau N := Nat.cast_pos.mpr
    (card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr (NeZero.ne N)⟩)
  have hb (χ : DirichletCharacter ℂ N) (hχ : χ ∈ lowerSet N) :
      ‖wave D A χ‖^2 ≤ (7 * √N * (log N)^j)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (SignalLift.small hc hl hs ht χ (mem_filter.mp hχ).2) 2
  have hw := sum_le_sum hb
  rw [sum_const,nsmul_eq_mul] at hw
  have hv := hw.trans (mul_le_mul_of_nonneg_right (size N) (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (log N)^k)).trans ?_
  apply le_of_mul_le_mul_right _ htau
  rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hm := mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ √N * (N:ℝ))
  rw [pow_add,pow_mul,← mul_assoc (√N) (√N),Real.mul_self_sqrt (Nat.cast_nonneg _)] at hm
  linarith only [hm,mul_le_mul_of_nonneg_right (TraceConductors.phi N) (Nat.cast_nonneg (α:=ℝ) N)]

end
end SignalBudget
