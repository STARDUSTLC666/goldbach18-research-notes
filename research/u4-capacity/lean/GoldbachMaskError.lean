import GoldbachMaskBudget

/-!
# Uniform signed estimate after imposing arbitrary local masks
-/

namespace MaskError
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open MaskSplit MaskBudget AvoidRows

theorem transfer {C : ℝ} {N : ℕ} {D A : Finset ℕ} (hc : 0 ≤ C) (hl : 1 ≤ log N)
    (hs : Shape N D A) (ht : Tests C N D A) {P : Finset ℕ} {R : Table} {Y : ℝ}
    (hY : 1 ≤ Y) (hp : ∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ Y ∧ R p ⊆ range p)
    (k m a : ℕ) (hm : 1 ≤ m) (hQ : (m:ℝ)*Y^k ≤ sqrt N) :
    |gap D A P R m a| ≤ budget N (4*tolerance C N+1) P R m Y k := by
  have hy := zero_le_one.trans hY
  have htol : 0 ≤ tolerance C N := by
    have := zero_le_one.trans hl
    unfold tolerance
    positivity
  let H := 4*tolerance C N + 1
  have hH : 1 ≤ H := le_add_of_nonneg_left (by positivity)
  have h₀ := zero_le_one.trans hH
  induction P using Finset.induction_on generalizing k m a with
  | empty =>
    have hq := (le_mul_of_one_le_right (Nat.cast_nonneg m) (one_le_pow₀ hY)).trans hQ
    refine (MaskBudget.empty hc hl hs ht R a hm hq).trans ?_
    simp only [budget,growth,prod_empty,one_mul]
    exact (le_add_of_nonneg_right zero_le_one).trans
      ((le_mul_of_one_le_right h₀ (one_le_pow₀ hY)).trans (le_add_of_nonneg_left
        (by positivity)))
  | @insert p P hne ih =>
    have h := hp p (mem_insert_self _ _)
    have hh := fun q (hq : q ∈ P) => hp q (mem_insert_of_mem hq)
    cases k with
    | zero =>
      refine (first hs (insert p P) R a hm).trans ?_
      rw [budget,pow_zero,pow_zero,div_one,mul_one]
      exact (add_le_add le_rfl hH).trans (le_mul_of_one_le_left (by positivity)
        (MaskBudget.ge _ _))
    | succ k =>
      have hr := ih hh (k+1) m a hm hQ
      have hc' := MaskBudget.add_cost (m:=m) N h₀ P R k hne h.1.pos h.2.1
      by_cases hd : p ∣ m
      · have hnn : 0 ≤ budget N H P R (m*p) Y k :=
          mul_nonneg (zero_le_one.trans (MaskBudget.ge _ _)) (by positivity)
        have hle := (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hnn)).trans hc'
        rw [MaskSplit.gap,repeat_prime D P R a hd,repeat_prime A P R a hd]
        split
        · rw [sub_self,abs_zero]
          exact ((abs_nonneg _).trans hr).trans hle
        exact hr.trans hle
      have hcop := (h.1.coprime_iff_not_dvd.mpr hd).symm
      obtain ⟨b,hb⟩ := signed D A P R a hcop h.2.2
      have h₁ : ((m*p:ℕ):ℝ)*Y^k ≤ sqrt N := by
        rw [Nat.cast_mul,mul_assoc]
        rw [pow_succ'] at hQ
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.2.1
          (by positivity)) (Nat.cast_nonneg _)).trans hQ
      rw [hb]
      refine (abs_sub _ _).trans ((add_le_add hr ((abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun r (_ : r ∈ R p) => ih hh k (m*p) (b r)
          (Nat.mul_pos hm h.1.pos) h₁))).trans ?_)
      rw [sum_const,nsmul_eq_mul]
      exact hc'

end
end MaskError
