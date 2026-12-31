import GoldbachBalanceGate
import GoldbachBalancePolynomial

/-!
# Two moments of the product of the sieve square and the discrepancy polynomial
-/

namespace BalanceEnvelope
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open PrimeFamilies BalanceSignal BalanceMask ProductMean ProductSum ProductSeries
open BalancePolynomial (lift)

def weight (P B U : Finset ℕ) (z k : ℕ) (a : ℝ) (n : ℕ) :=
  (linear P zeros z n)^2 * lift k (a * statistic B U n)

theorem nonneg (P B U : Finset ℕ) (z : ℕ) {k : ℕ} (he : Even k) (a : ℝ) (n : ℕ) :
    0 ≤ weight P B U z k a n :=
  mul_nonneg (sq_nonneg _) (BalancePolynomial.nonnegative he _)

theorem double {P B : Finset ℕ} {U : Finset ℕ} {a : ℝ} {f : ℕ → ℝ}
    (hg : good P) (hi : B ⊆ P) (hf : expansion P f) (hn : ∀ n, 0 ≤ f n) (ha : |a| ≤ 1/2) :
    mean (value P) (fun n => f n * (exp (a * statistic B U n) + exp (-(a * statistic B U n)))) ≤
      2 * mean (value P) f * exp (a^2 * total B U) := by
  have h₁ := BalanceGate.estimate hg hi U ha hf hn
  have h₂ := BalanceGate.estimate hg hi U (by simpa using ha : |-a| ≤ 1/2) hf hn
  simp only [neg_mul,neg_sq] at h₂
  unfold mean at *
  simp_rw [mul_add]
  rw [sum_add_distrib,add_div]
  linarith only [h₁,h₂]

theorem first {P B : Finset ℕ} (hv : ProductWeights.valid P zeros) (hi : B ⊆ P)
    (U : Finset ℕ) (z : ℕ) {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : |a| ≤ 1/2) :
    mean (value P) (weight P B U z k a) ≤
      2 * (AvoidRows.density P zeros * ProductWeights.share P zeros z) * exp (a^2 * total B U) := by
  rw [← ProductSum.second hv z]
  exact (ProductMean.monotone (value P) fun n => mul_le_mul_of_nonneg_left
    (BalancePolynomial.upper hk (a*statistic B U n)) (sq_nonneg (linear P zeros z n))).trans
    (double hv.1 hi (BalanceMask.square (sieve P z)) (fun _ => sq_nonneg _) ha)

theorem squared {k : ℕ} (he : Even k) (hk : 0 < k) (x : ℝ) :
    (lift k x)^2 ≤ 2 * (exp (2*x) + exp (-(2*x))) := by
  have h := pow_le_pow_left₀ (BalancePolynomial.nonnegative he x) (BalancePolynomial.upper hk x) 2
  rw [show -(2*x) = 2*(-x) by ring,two_mul x, two_mul (-(x:ℝ)), Real.exp_add,Real.exp_add]
  linarith only [h,sq_nonneg (exp x - exp (-x))]

theorem second {P B : Finset ℕ} (hv : ProductWeights.valid P zeros) (hi : B ⊆ P)
    (U : Finset ℕ) (z : ℕ) {k : ℕ} (he : Even k) (hk : 0 < k) {a : ℝ} (ha : |2*a| ≤ 1/2) :
    mean (value P) (fun n => (weight P B U z k a n)^2) ≤
      4 * exp (15 * AvoidRows.mass P zeros + (2*a)^2 * total B U) := by
  let f := fun n => ((linear P zeros z n)^2)^2
  let v := fun n => f n * (exp (2*a*statistic B U n) + exp (-(2*a*statistic B U n)))
  have h (n : ℕ) : (weight P B U z k a n)^2 ≤ 2 * v n := by
    rw [weight,mul_pow]
    refine (mul_le_mul_of_nonneg_left (squared he hk _) (sq_nonneg _)).trans_eq ?_
    unfold v f
    rw [mul_assoc (2:ℝ) a,mul_left_comm]
  have h₁ : mean (value P) v ≤ 2 * mean (value P) f * exp ((2*a)^2 * total B U) :=
    double hv.1 hi (BalanceMask.square (BalanceMask.square (sieve P z))) (fun _ => sq_nonneg _) ha
  have h₂ : mean (value P) f ≤ exp (15 * AvoidRows.mass P zeros) := ProductMoment.bound hv z
  have he' : mean (value P) (fun n => 2 * v n) = 2 * mean (value P) v := by
    rw [mean,mean,← mul_sum,mul_div_assoc]
  refine (ProductMean.monotone _ h).trans ?_
  rw [he',exp_add]
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (exp_pos ((2*a)^2 * total B U)).le]

end
end BalanceEnvelope
