import GoldbachAvoidError

/-!
# Sieve recurrence and the probability of avoiding many forbidden classes
-/

namespace AvoidSieve
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open AvoidRows AvoidError

theorem estimate (N : ℕ) {P : Finset ℕ} {R : Table} {Y : ℝ} (hY : 1 ≤ Y)
    (hp : ∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ Y ∧ R p ⊆ range p)
    (k m a : ℕ) (hm : 1 ≤ m) (hc : ∀ p ∈ P, m.Coprime p) :
    |delta N P R m a| ≤ budget N P R m Y k := by
  induction P using Finset.induction_on generalizing k m a with
  | empty =>
    simp only [delta,budget,growth,density,prod_empty,one_mul,mul_one]
    exact (AvoidRows.count hm a R).trans ((one_le_pow₀ hY).trans
      (le_add_of_nonneg_left (by positivity)))
  | @insert p P hne ih =>
    have h := hp p (mem_insert_self _ _)
    have h' := hc p (mem_insert_self _ _)
    have hh := fun q (hq : q ∈ P) => hp q (mem_insert_of_mem hq)
    cases k with
    | zero => exact start hm a Y fun q hq => ⟨(hp q hq).1.pos,(hp q hq).2.2⟩
    | succ k =>
      obtain ⟨b,hb⟩ := chop N P R a hne h' h.2.2
      have hi (q : ℕ) (hq : q ∈ P) : (m*p).Coprime q :=
        (hc q (mem_insert_of_mem hq)).mul_left ((Nat.coprime_primes h.1 (hh q hq).1).mpr
          (fun h => hne (h.symm ▸ hq)))
      rw [hb]
      refine (abs_sub _ _).trans ((add_le_add
        (ih hh (k+1) m a hm (fun q hq => hc q (mem_insert_of_mem hq)))
        ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r (_ : r ∈ R p) =>
          ih hh k (m*p) (b r) (Nat.mul_pos hm h.1.pos) hi))).trans ?_)
      rw [sum_const,nsmul_eq_mul]
      exact add_cost N P R k hne h.1.pos h.2.1

theorem chance {P : Finset ℕ} {R : Table} (hr : ∀ p ∈ P, 0 < p ∧ R p ⊆ range p) :
    density P R ≤ exp (-mass P R) := by
  rw [mass,← sum_neg_distrib,Real.exp_sum]
  exact prod_le_prod₀ (fun p hp => sub_nonneg.mpr (rate (hr p hp).1 (hr p hp).2).2)
    fun p _ => by linarith only [Real.add_one_le_exp (-freq R p)]

theorem weight (P : Finset ℕ) (R : Table) : growth P R ≤ exp (2*mass P R) := by
  rw [mass,mul_sum,Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => by unfold freq; positivity)
    fun p _ => by linarith only [Real.add_one_le_exp (2*freq R p)]

theorem upper (N : ℕ) {P : Finset ℕ} {R : Table} {Y : ℝ} (hY : 1 ≤ Y)
    (hp : ∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ Y ∧ R p ⊆ range p) (k : ℕ) :
    ((left N P R 1 0).card:ℝ) ≤ (N:ℝ)*exp (-mass P R) +
      exp (2*mass P R)*((N:ℝ)/2^k + Y^k) := by
  have h := (abs_le.mp (estimate N hY hp k 1 0 le_rfl
    (fun q _ => Nat.coprime_one_left _))).2
  rw [delta,budget,Nat.cast_one,div_one] at h
  have hY' := zero_le_one.trans hY
  exact (sub_le_iff_le_add'.mp h).trans (add_le_add
    (mul_le_mul_of_nonneg_left (chance (fun q hq => ⟨(hp q hq).1.pos,(hp q hq).2.2⟩))
      (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right (weight _ _) (by positivity)))

end
end AvoidSieve
