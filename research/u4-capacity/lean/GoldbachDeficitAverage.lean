import GoldbachDeficitDensity

/-!
# Independent choices of primes recover an exponential weight on every integer
-/

namespace DeficitAverage
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open AvoidRows DeficitMass DeficitDensity PrimeFamilies
open ProductWeights (mix expand)

def chance (a : ℕ → ℝ) (p : ℕ) := 1 - exp (-a p)
def prob (B : Finset ℕ) (a : ℕ → ℝ) (J : Finset ℕ) :=
  mix B J (chance a) (fun p => exp (-a p))
def penalty (B : Finset ℕ) (R : Table) (a : ℕ → ℝ) (n : ℕ) :=
  ∑ p ∈ B, if n % p ∈ R p then a p else 0
def gain (B : Finset ℕ) (R : Table) (a : ℕ → ℝ) :=
  ∑ p ∈ B, chance a p * share R p

theorem one (B : Finset ℕ) (a : ℕ → ℝ) : ∑ J ∈ B.powerset, prob B a J = 1 := by
  unfold prob
  rw [expand]
  simp [chance]

theorem pos {B : Finset ℕ} {a : ℕ → ℝ} (ha : ∀ p ∈ B, 0 ≤ a p) (J : Finset ℕ) :
    0 ≤ prob B a J := by
  refine prod_nonneg fun p hp => ?_
  split
  · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ha p hp)))
  exact (exp_pos _).le

theorem transform (B : Finset ℕ) (a f : ℕ → ℝ) :
    ∑ J ∈ B.powerset, prob B a J * ∏ p ∈ J, f p =
      ∏ p ∈ B, (chance a p * f p + exp (-a p)) := by
  rw [← expand]
  refine sum_congr rfl fun J hj => ?_
  have he : B.filter (fun p => p ∈ J) = J := by
    ext p
    exact mem_filter.trans ⟨And.right,fun hp => ⟨mem_powerset.mp hj hp,hp⟩⟩
  have hx : ∏ p ∈ J, f p = ∏ p ∈ B, if p ∈ J then f p else 1 := by rw [← prod_filter,he]
  rw [hx,prob,mix,mix,← prod_mul_distrib]
  exact prod_congr rfl fun p _ => by split <;> simp

theorem point (B : Finset ℕ) (R : Table) (a : ℕ → ℝ) (n : ℕ) :
    ∑ J ∈ B.powerset, (if avoids J R n then prob B a J else 0) =
      exp (-penalty B R a n) := by
  let f := fun p => if n % p ∈ R p then (0:ℝ) else 1
  have he (J : Finset ℕ) (_ : J ∈ B.powerset) :
      (if avoids J R n then prob B a J else 0) = prob B a J * ∏ p ∈ J, f p := by
    by_cases h : avoids J R n
    · rw [ite_eq_left h,prod_eq_one (fun p hp => ite_eq_right (h p hp) : ∀ p ∈ J, f p = 1),mul_one]
    rw [ite_eq_right h]
    unfold avoids at h
    push Not at h
    obtain ⟨p,hp,hp'⟩ := h
    rw [prod_eq_zero hp (show f p = 0 from ite_eq_left hp'),mul_zero]
  rw [sum_congr rfl he,transform,penalty,← sum_neg_distrib,Real.exp_sum]
  refine prod_congr rfl fun p hp => ?_
  by_cases h : n % p ∈ R p <;> simp [f,h,chance]

theorem moment {B : Finset ℕ} {R : Table} (hg : good B) (hr : valid B R) (a : ℕ → ℝ) :
    ∑ J ∈ B.powerset, prob B a J * remaining J R ≤ exp (-gain B R a) := by
  unfold remaining
  rw [transform,gain,← sum_neg_distrib,Real.exp_sum]
  refine prod_le_prod₀ (fun p hp => ?_) fun p hp => ?_
  · have h := range_share (hg p hp) (hr p hp)
    nlinarith only [h.2,mul_nonneg (exp_pos (-a p)).le h.1,
      show chance a p = 1 - exp (-a p) from rfl]
  unfold chance
  linarith only [add_one_le_exp (-((1 - exp (-a p)) * share R p))]

end
end DeficitAverage
