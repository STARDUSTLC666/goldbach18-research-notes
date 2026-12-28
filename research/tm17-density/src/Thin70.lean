import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.NumberTheory.PrimeCounting

/-! A sieve bound with no dependence on the left endpoint. In particular,
no prime number theorem or conjecture on primes in short intervals is used. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace TM17.Uniform
open Finset

private theorem productBound (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    0 ≤ ∏ p ∈ s, (1 - (p : ℝ)⁻¹) ∧
      (∏ p ∈ s, (1 - (p : ℝ)⁻¹)) * (1 + ∑ p ∈ s, (p : ℝ)⁻¹) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    obtain ⟨nn,le⟩ := ih fun p hp => hs p (mem_insert_of_mem hp)
    have h : 1 ≤ (x : ℝ) := by exact_mod_cast (hs x (mem_insert_self x s)).one_lt.le
    have lo : 0 ≤ (x : ℝ)⁻¹ := by positivity
    have hi : (x : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h
    have sm : 0 ≤ ∑ p ∈ s, (p : ℝ)⁻¹ := sum_nonneg fun _ _ => by positivity
    rw [prod_insert hx,sum_insert hx]
    refine ⟨mul_nonneg (sub_nonneg.mpr hi) nn, ?_⟩
    rw [mul_comm (1 - (x : ℝ)⁻¹),mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg lo sm]) nn) le

theorem smallModulus (k : ℕ) : ∃ a : ℕ, 0 < a ∧ k * a.totient ≤ a := by
  obtain ⟨n,h⟩ : ∃ n : ℕ, (k : ℝ) < ∑ p ∈ n.primesBelow, (p : ℝ)⁻¹ := by
    by_contra! h
    refine not_summable_one_div_on_primes (summable_of_sum_range_le (c:=(k:ℝ))
      (fun n => Set.indicator_nonneg (fun _ _ => by positivity) _) fun n => ?_)
    simpa only [Nat.primesBelow,sum_filter,Set.indicator,Set.mem_ofPred_eq,one_div] using h n
  let a := n.factorial
  have pos : 0<a := Nat.factorial_pos n
  have sub : n.primesBelow ⊆ a.primeFactors := by
    intro p hp
    obtain ⟨lt,pr⟩ := Nat.mem_primesBelow.mp hp
    exact Nat.mem_primeFactors.mpr ⟨pr,Nat.dvd_factorial pr.pos lt.le,pos.ne'⟩
  have bound : (k : ℝ) ≤ 1 + ∑ p ∈ a.primeFactors, (p : ℝ)⁻¹ :=
    le_trans h.le (le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
      (by simp))
  obtain ⟨nn,le⟩ := productBound a.primeFactors fun _ hp => (Nat.mem_primeFactors.mp hp).1
  have coe := congrArg (fun z : ℚ => (z : ℝ)) (Nat.totient_eq_mul_prod_factors a)
  simp only [Rat.cast_mul,Rat.cast_prod,Rat.cast_natCast,Rat.cast_sub,Rat.cast_one,
    Rat.cast_inv] at coe
  have b : (k : ℝ) * (a.totient : ℝ) ≤ (a : ℝ) := by
    rw [coe,mul_comm (k:ℝ),mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left bound nn).trans le)
      (Nat.cast_nonneg a)).trans_eq (mul_one _)
  exact ⟨a,pos,by exact_mod_cast b⟩

theorem primeWindow {a : ℕ} (pos : 0<a) (x N : ℕ) :
    ((Ico x (x+N)).filter Nat.Prime).card ≤
      (a+1) + a.totient * (N / a + 1) := by
  have sub : (Ico x (x+N)).filter Nat.Prime ⊆
      range (a+1) ∪ (Ico x (x+N)).filter (Nat.Coprime a) := by
    intro p hp
    obtain ⟨mem,hp⟩ := mem_filter.mp hp
    by_cases h : p ≤ a
    · exact mem_union_left _ (mem_range.mpr (by omega))
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem,(Nat.coprime_of_lt_prime pos.ne' (by omega) hp).symm⟩)
  exact le_trans ((card_le_card sub).trans (card_union_le _ _))
    (Nat.add_le_add (card_range (a+1)).le (Nat.Ico_filter_coprime_le x N pos.ne'))

end TM17.Uniform

#print axioms TM17.Uniform.smallModulus
#print axioms TM17.Uniform.primeWindow
