import GoldbachWholeEnergy

/-!
# Square-root loss in the modulus, including all nonreduced residues
-/

namespace RootTransfer
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open CharacterEnergy

theorem energy {C : ℝ} {N q : ℕ} {D A : Finset ℕ}
    (hc : 0 ≤ C) (hl : 1 ≤ log N)
    (hs : Shape N D A) (ht : Tests C N D A) (hq : 0 < q) (hQ : (q:ℝ) ≤ sqrt N) :
    ∑ r ∈ range q, (gapAt q D A r)^2 ≤ 10 * (tolerance C N)^2 := by
  have h : (q:ℝ) ≤ tolerance C N :=
    hQ.trans (le_mul_of_one_le_right (sqrt_nonneg _) (one_le_rpow hl hc))
  have h₀ := (Nat.cast_nonneg _).trans h
  refine (WholeEnergy.squared hq hQ hs ht).trans ?_
  have h₁ := pow_le_pow_left₀ (show 0 ≤ tolerance C N + 2*q by positivity)
    (show tolerance C N + 2*q ≤ 3 * tolerance C N by linarith) 2
  linarith only [h₁]

theorem variation {C : ℝ} {N q : ℕ} {D A : Finset ℕ}
    (hc : 0 ≤ C) (hl : 1 ≤ log N)
    (hs : Shape N D A) (ht : Tests C N D A) (hq : 0 < q) (hQ : (q:ℝ) ≤ sqrt N) :
    ∑ r ∈ range q, |gapAt q D A r| ≤ 4 * sqrt q * tolerance C N := by
  have h := sum_mul_sq_le_sq_mul_sq (range q) (fun _ => (1:ℝ))
    (fun r => |gapAt q D A r|)
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,sq_abs] at h
  have hp : 0 ≤ tolerance C N := by
    unfold tolerance
    have := Real.log_natCast_nonneg N
    positivity
  refine le_of_sq_le_sq ?_ (by positivity)
  refine h.trans ((mul_le_mul_of_nonneg_left (energy hc hl hs ht hq hQ)
    (Nat.cast_nonneg _)).trans ?_)
  rw [mul_pow,mul_pow,sq_sqrt (Nat.cast_nonneg _)]
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (sq_nonneg (tolerance C N))]

theorem periodic {C : ℝ} {N q : ℕ} {D A : Finset ℕ} {g : ℕ → ℝ} {M : ℝ}
    (hc : 0 ≤ C) (hl : 1 ≤ log N)
    (hs : Shape N D A) (ht : Tests C N D A) (hq : 0 < q) (hQ : (q:ℝ) ≤ sqrt N)
    (hg : PeriodicAt q g) (hu : ∀ n, |g n| ≤ M) :
    |(∑ d ∈ D, g d) - (∑ a ∈ A, g a)| ≤ 4 * sqrt q * tolerance C N * M := by
  rw [by_class hq hg,by_class hq hg,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (variation hc hl hs ht hq hQ)
    ((abs_nonneg _).trans (hu 0)))
  rw [sum_mul]
  refine sum_le_sum fun r _ => ?_
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hu r) (abs_nonneg _)

theorem union {C : ℝ} {N q : ℕ} {D A : Finset ℕ}
    (hc : 0 ≤ C) (hl : 1 ≤ log N)
    (hs : Shape N D A) (ht : Tests C N D A) (hq : 0 < q) (hQ : (q:ℝ) ≤ sqrt N)
    (R : Finset ℕ) :
    |((D.filter fun d => d % q ∈ R).card:ℝ) - (A.filter fun a => a % q ∈ R).card| ≤
      4 * sqrt q * tolerance C N := by
  let g (n : ℕ) : ℝ := if n % q ∈ R then 1 else 0
  have h : PeriodicAt q g := fun a b h => by unfold g; rw [show a % q = b % q from h]
  have hu (n : ℕ) : |g n| ≤ 1 := by unfold g; split <;> simp
  simpa only [g,sum_boole,mul_one] using periodic hc hl hs ht hq hQ h hu

end
end RootTransfer
