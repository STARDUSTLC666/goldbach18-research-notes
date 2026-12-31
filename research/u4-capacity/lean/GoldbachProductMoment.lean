import GoldbachProductSum

/-!
# Uniform fourth moment for masks with a bounded sum of local densities
-/

namespace ProductMoment
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open AvoidRows PrimeFamilies ProductMean ProductWeights ProductAtoms ProductSum

def major (R : Table) (p n : ℕ) := 1 - freq R p + |bias R p n|

theorem majorant {P : Finset ℕ} {R : Table} (hv : valid P R) (z n : ℕ) :
    |linear P R z n| ≤ tensor P (major R) n := by
  have h := (abs_sum_le_sum_abs (fun J => term P R J n) (cuts P z)).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ P.powerset) (fun _ _ _ => abs_nonneg _))
  refine h.trans_eq ?_
  let f := fun p => |bias R p n|
  let g := fun p => 1 - freq R p
  have he (J : Finset ℕ) (_ : J ∈ P.powerset) : |term P R J n| = mix P J f g := by
    rw [term,tensor,Finset.abs_prod]
    refine prod_congr rfl fun p hp => ?_
    rw [atom]
    by_cases hh : p ∈ J
    · simp only [hh,ite_true,f]
    simp only [hh,ite_false,g,abs_of_nonneg (sub_nonneg.mpr (rate (hv.1 p hp).pos (hv.2 p hp)).2)]
  rw [sum_congr rfl he,expand]
  exact prod_congr rfl fun _ _ => add_comm _ _

theorem bound {P : Finset ℕ} {R : Table} (hv : valid P R) (z : ℕ) :
    mean (value P) (fun n => ((linear P R z n)^2)^2) ≤ exp (15 * mass P R) := by
  let f := fun p n => (major R p n)^4
  have ht : ∀ p ∈ P, PeriodicAt p (f p) := by
    intro p _ a b e
    unfold f major bias
    rw [show a % p = b % p from e]
  have h (n : ℕ) : ((linear P R z n)^2)^2 ≤ tensor P f n := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (majorant hv z n) 4
    rw [Even.pow_abs (by decide : Even 4),tensor,← prod_pow] at hh
    rw [← pow_mul]
    exact hh
  refine (monotone (value P) h).trans ?_
  rw [formula hv.1 f ht,mass,mul_sum,Real.exp_sum]
  refine prod_le_prod₀ (fun p _ => div_nonneg
    (sum_nonneg fun n _ => by unfold f; positivity) (Nat.cast_nonneg _)) fun p hp => ?_
  exact (fourth (hv.1 p hp).pos (hv.2 p hp)).trans
    ((add_comm _ _).trans_le (Real.add_one_le_exp _))

end
end ProductMoment
