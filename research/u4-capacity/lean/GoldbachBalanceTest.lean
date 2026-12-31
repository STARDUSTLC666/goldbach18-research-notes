import GoldbachBalanceTune

/-!
# The tuned polynomial has a small periodic mean and a large empirical sum
-/

namespace BalanceTest
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open BalanceLevels BalanceTune BalanceSignal DeficitBudget DeficitDensity PrimeFamilies
  BalanceMask ProductSeries ProductSum
open MarkedUniform (levelZ)

def test (N m : ℕ) (U : Finset ℕ) :=
  BalanceEnvelope.weight (usable N m) (small N m) U (sieveLevel N) (depth N)
    (rate N (discrepancy N m U))

theorem nonneg {N : ℕ} (h : Ready N) (m : ℕ) (U : Finset ℕ) : ∀ n, 0 ≤ test N m U n :=
  BalanceEnvelope.nonneg _ _ _ _ (degree h).2.1 _

theorem short {N : ℕ} (h : Ready N) (m : ℕ) (U : Finset ℕ) :
    series (value (usable N m)) (level N) (level N) (test N m U) := by
  have hv := BalanceSieve.valid N m
  have hs := (sizes h).2.2.2
  obtain ⟨_,_,_,ha,_⟩ := tune h (positive N m U)
  have hh := BalanceShort.affine hv.1 (sub N m) hs.1 (fun _ hp => inside h hp)
    (degree h).1 ha U
  exact BalanceShort.widen (BalanceShort.mul (square (ProductSum.short hv (sieveLevel N)))
    (BalanceShort.pow hh (depth N))) hs.2 hs.2

theorem first {N : ℕ} (h : Ready N) (m : ℕ) (U : Finset ℕ) :
    mean (value (usable N m)) (test N m U) ≤
      2 * AvoidRows.density (usable N m) zeros * score N m U := by
  obtain ⟨_,_,_,ha,_,hx,_⟩ := tune h (positive N m U)
  have hv := BalanceSieve.valid N m
  refine (BalanceEnvelope.first hv (sub N m) U (sieveLevel N) (degree h).1 ha).trans ?_
  have hd := ProductCount.density_nonneg hv
  refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hd
    (BalanceSieve.upper _ _ _)) (by norm_num)) (exp_le_exp.mpr hx) (exp_pos _).le (by positivity)

theorem second {N : ℕ} (h : Ready N) (m : ℕ) (U : Finset ℕ) :
    mean (value (usable N m)) (fun n => (test N m U n)^2) ≤ (log N)^75 := by
  obtain ⟨_,_,_,_,ha,_,hx⟩ := tune h (positive N m U)
  have hv := BalanceSieve.valid N m
  refine (BalanceEnvelope.second hv (sub N m) U (sieveLevel N) (degree h).2.1
    (degree h).1 ha).trans ?_
  have hp := zero_lt_one.trans_le h.hl
  have hy : 4 ≤ log N := by linarith only [h.hll,h.hL]
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by norm_num)
    (exp_pos _).ne',Real.log_exp,Real.log_pow]
  push_cast
  unfold BalanceTune.discrepancy at hx ⊢
  linarith only [hx,Real.log_le_log (by norm_num : (0:ℝ) < 4) hy,
    BalanceSieve.control h m,h.hll]

theorem lower {N : ℕ} (h : Ready N) (m : ℕ) {U : Finset ℕ}
    (hu : FreeCoverage.rough (levelZ N) U) :
    U.card * (score N m U)^2 ≤ 4 * ∑ n ∈ U, test N m U n := by
  have hf (n : ℕ) (hn : n ∈ U) (p : ℕ) (hp : p ∈ usable N m) : ¬ p ∣ n :=
    hu n hn p (PrimeWindow.nested (show ExplicitCertificates.cutoff N ≤ levelZ N from
      le_self_pow₀ (sizes h).1.le (by decide)) (mem_filter.mp hp).1)
  obtain ⟨ht,ht',ha,_⟩ := tune h (positive N m U)
  obtain ⟨hk,he,_⟩ := degree h
  have hl := BalancePolynomial.empirical he hk ht ht' ha (primes N m)
    (fun n hn p hp => hf n hn p (sub N m hp))
  rw [score,sq,← exp_add,show ∀ t : ℝ, t/4+t/4 = t/2 by intro t; ring]
  refine hl.trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  have h₀ : AvoidRows.avoids (usable N m) zeros n := fun p hp he' =>
    hf n hn p hp (Nat.dvd_of_mod_eq_zero (mem_singleton.mp he'))
  rw [test,BalanceEnvelope.weight,on_survivors h₀,← mul_assoc]
  exact le_mul_of_one_le_left (BalancePolynomial.nonnegative he _)
    (by nlinarith only [BalanceSieve.enough h m,sq_nonneg (ProductWeights.share (usable N m) zeros (sieveLevel N) - 1/2)])

end
end BalanceTest
