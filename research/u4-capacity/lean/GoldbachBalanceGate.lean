import GoldbachBalanceMask
import GoldbachBalanceSignal

/-!
# The exponential tilt preserves the full divisibility profile
-/

namespace BalanceGate
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open BalanceLocal BalanceVariance BalanceMask BalanceSignal ProductMean PrimeFamilies

def factor (a : ℝ) (U : Finset ℕ) (p : ℕ) :=
  avg p (fun r => exp (a * centered U p r))

def gate (B U : Finset ℕ) (a : ℝ) (p n : ℕ) :=
  if p ∈ B then (if n % p = 0 then factor a U p else exp (a * centered U p (n % p))) else 1

theorem limits {p : ℕ} (hp : p.Prime) (U : Finset ℕ) {a : ℝ} (ha : |a| ≤ 1/2) :
    1 ≤ factor a U p ∧ factor a U p ≤ exp (a^2 * energy U p) := by
  rw [factor,avg,le_div_iff₀ (gt hp),div_le_iff₀ (gt hp)]
  constructor
  · have h := sum_le_sum fun r (_ : r ∈ units p) => add_one_le_exp (a * centered U p r)
    rw [sum_add_distrib,← mul_sum,zero hp,mul_zero,zero_add,sum_const,nsmul_eq_mul,count hp] at h
    rw [one_mul]
    simpa only [mul_one] using h
  exact (mgf hp U ha).trans (by
    rw [mul_comm (exp _),add_comm 1]
    exact mul_le_mul_of_nonneg_left (add_one_le_exp _) (gt hp).le)

theorem neutral_gate {p : ℕ} (hp : p.Prime) (B U : Finset ℕ) (a : ℝ) :
    neutral p (gate B U a p) := by
  constructor
  · intro n m e
    unfold gate
    rw [show n % p = m % p from e]
  by_cases hb : p ∈ B
  · have he (n : ℕ) (hn : n ∈ units p) :
        gate B U a p n = exp (a * centered U p n) := by
      obtain ⟨h₁,h₂⟩ := mem_erase.mp hn
      simp [gate,hb,Nat.mod_eq_of_lt (mem_range.mp h₂),h₁]
    rw [sum_congr rfl he,gate,ite_eq_left hb, Nat.zero_mod,ite_eq_left rfl,factor,avg,
      mul_div_cancel₀ _ (gt hp).ne']
  simp [gate,hb,count hp]

theorem upper {P B : Finset ℕ} (hg : good P) (hi : B ⊆ P) (U : Finset ℕ)
    {a : ℝ} (ha : |a| ≤ 1/2) :
    tensor P (gate B U a) 0 ≤ exp (a^2 * total B U) := by
  have he : P.filter (fun p => p ∈ B) = B := by
    ext p
    exact mem_filter.trans ⟨And.right,fun h => ⟨hi h,h⟩⟩
  simp only [tensor,gate,Nat.zero_mod,ite_true,← prod_filter,he,total,mul_sum,Real.exp_sum]
  exact prod_le_prod₀ (fun p h => zero_le_one.trans (limits (hg p (hi h)) U ha).1)
    fun p h => (limits (hg p (hi h)) U ha).2

theorem dominates {P B : Finset ℕ} (hg : good P) (hi : B ⊆ P) (U : Finset ℕ)
    {a : ℝ} (ha : |a| ≤ 1/2) (n : ℕ) :
    exp (a * statistic B U n) ≤ tensor P (gate B U a) n := by
  have he : P.filter (fun p => p ∈ B) = B := by
    ext p
    exact mem_filter.trans ⟨And.right,fun h => ⟨hi h,h⟩⟩
  rw [statistic,mul_sum,exp_sum]
  unfold tensor gate
  rw [← prod_filter,he]
  refine prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun p hp => ?_
  rw [signal]
  split
  · rw [mul_zero,exp_zero]
    exact (limits (hg p (hi hp)) U ha).1
  exact le_rfl

theorem estimate {P B : Finset ℕ} (hg : good P) (hi : B ⊆ P)
    (U : Finset ℕ) {a : ℝ} (ha : |a| ≤ 1/2)
    {f : ℕ → ℝ} (hf : expansion P f) (hn : ∀ n, 0 ≤ f n) :
    mean (value P) (fun n => f n * exp (a * statistic B U n)) ≤
      mean (value P) f * exp (a^2 * total B U) := by
  refine (monotone _ fun n => mul_le_mul_of_nonneg_left (dominates hg hi U ha n) (hn n)).trans ?_
  rw [preserve hg hf (fun p hp => neutral_gate (hg p hp) _ _ _)]
  exact mul_le_mul_of_nonneg_left (upper hg hi U ha)
    (div_nonneg (sum_nonneg fun n _ => hn n) (Nat.cast_nonneg _))

end
end BalanceGate
