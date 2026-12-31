import GoldbachDeficitAverage

/-!
# The incidence lower bound with multiplicities and its exponential consequence
-/

namespace DeficitLower
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open AvoidRows DeficitMass DeficitAverage PrimeFamilies
open ProductScarce (size)

def thin (U : Finset ℕ) (p : ℕ) :=
  (range p).filter fun r => r ≠ 0 ∧ 4 * ((p:ℝ)-1) * size U (p,r) ≤ U.card

theorem valid_thin (U B : Finset ℕ) : valid B (thin U) := by
  intro p _
  exact ⟨filter_subset _ _,fun h => (mem_filter.mp h).2.1 rfl⟩

theorem tangent {U : Finset ℕ} {f : ℕ → ℝ} {x : ℝ}
    (h : ∑ n ∈ U, f n ≤ U.card*x) :
    (U.card:ℝ)*exp (-x) ≤ ∑ n ∈ U, exp (-f n) := by
  have ht (n : ℕ) (_ : n ∈ U) : (x - f n + 1)*exp (-x) ≤ exp (-f n) := by
    refine (mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le).trans_eq ?_
    rw [← exp_add,show x - f n + -x = -f n by ring]
  refine le_trans ?_ (sum_le_sum ht)
  rw [← sum_mul,sum_add_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le

theorem counting (B U : Finset ℕ) (R : Table) (a : ℕ → ℝ) :
    ∑ n ∈ U, penalty B R a n = ∑ p ∈ B, a p * ∑ r ∈ R p, size U (p,r) := by
  unfold penalty
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  have h (r : ℕ) (_ : r ∈ R p) :
      a p * size U (p,r) = ∑ n ∈ U, if n % p = r then a p else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  rw [mul_sum,sum_congr rfl h,sum_comm]
  exact sum_congr rfl fun n _ => by simp

theorem hits {B U : Finset ℕ} {R : Table} (hg : good B) (h : ∀ p ∈ B, R p ⊆ thin U p) :
    ∑ n ∈ U, penalty B R (fun _ => 1) n ≤ U.card*(total B R / 4) := by
  rw [counting,total,sum_div,mul_sum]
  refine sum_le_sum fun p hp => ?_
  have h₁ : 1 < (p:ℝ) := by exact_mod_cast (hg p hp).one_lt
  have h₂ : 0 < (p:ℝ)-1 := by linarith
  have hh := sum_le_sum (s:=R p) fun r hr => (mem_filter.mp (h p hp hr)).2.2
  rw [← mul_sum,sum_const,nsmul_eq_mul] at hh
  rw [one_mul,share]
  field_simp
  linarith only [hh]

theorem bound {B U : Finset ℕ} {R : Table} (hg : good B) (h : ∀ p ∈ B, R p ⊆ thin U p) :
    (U.card:ℝ)*exp (-(total B R / 4)) ≤ ∑ n ∈ U, exp (-penalty B R (fun _ => 1) n) :=
  tangent (hits hg h)

end
end DeficitLower
