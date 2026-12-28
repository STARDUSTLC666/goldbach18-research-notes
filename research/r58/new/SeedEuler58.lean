import SeedBalance57
/-! An elementary upper bound on a finite Euler product away from
the pole. Only positive terms and the integral test are needed. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Goldbach18.Seed58
open Finset Real
variable {a b p j k n : ℕ} {d : ℝ}

theorem tail (pos : 0 < d) :
    (∑' n : ℕ, (n:ℝ)^(-1-d)) ≤ 1+d⁻¹ := by
  have lt : -1-d < -1 := by linarith
  have summ := Real.summable_nat_rpow.mpr lt
  have succ := (summable_nat_add_iff 1).mpr summ
  have anti : AntitoneOn (fun x : ℝ => x^(-1-d)) (Set.Ici ((1:ℕ):ℝ)) := by
    intro x hx y _ le
    have H : (1:ℝ) ≤ x := by simpa using hx
    exact Real.rpow_le_rpow_of_nonpos (by linarith) le (by linarith)
  have t := AntitoneOn.tsum_comp_add_le_integral 1 anti
    (integrableOn_Ioi_rpow_of_lt lt (by norm_num)) (by
      intro x hx
      exact Real.rpow_nonneg (by simp at hx; linarith) _)
  rw [integral_Ioi_rpow_of_lt lt (by norm_num),Nat.cast_one,one_rpow,
    show -1-d+1 = -d by ring,neg_div_neg_eq,one_div] at t
  rw [summ.tsum_eq_zero_add,succ.tsum_eq_zero_add]
  simp only [Nat.cast_zero,Real.zero_rpow (show -1-d ≠ 0 by linarith),zero_add,
    Nat.cast_one,Real.one_rpow]
  exact add_le_add_right t _

theorem euler (pos : 0 < d) :
    (∏ p ∈ n.factorial.primeFactors, (1-(p:ℝ)^(-1-d))⁻¹) ≤ 1+d⁻¹ := by
  let f : ℕ →* ℝ :=
    { toFun := fun m => (m:ℝ)^(-1-d)
      map_one' := by simp
      map_mul' := by intro x y; rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)] }
  have sum : Summable f := Real.summable_nat_rpow.mpr (by linarith : -1-d < -1)
  let S := n.factorial.primeFactors
  have eq := EulerProduct.prod_filter_prime_geometric_eq_tsum_factoredNumbers sum S
  have all : S.filter Nat.Prime = S := filter_true_of_mem (fun _ h => (Nat.mem_primeFactors.mp h).1)
  rw [all] at eq
  change (∏ p ∈ S, (1-f p)⁻¹) ≤ _
  rw [eq]
  exact (Summable.tsum_subtype_le f _ (fun _ => Real.rpow_nonneg (by positivity) _) sum).trans
    (tail pos)

end Goldbach18.Seed58
#print axioms Goldbach18.Seed58.euler

