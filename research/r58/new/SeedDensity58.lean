import SeedEuler58
import SeedValuation58
/-! Lower density of integers coprime to a factorial.
The constant exp 4 is independent of the state count and of the cutoff. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Goldbach18.Seed58
open Finset Real
variable {a b p j k n : ℕ} {d : ℝ}

lemma single_factor (pos : 0 < d) (hp : p.Prime) :
    (1-(p:ℝ)⁻¹)⁻¹ ≤ exp (2*d*(Real.log p / p)) * (1-(p:ℝ)^(-1-d))⁻¹ := by
  let x : ℝ := p
  have hx : 2 ≤ x := by unfold x; exact_mod_cast hp.two_le
  have hx' : 0 < x := by linarith
  have low : (1:ℝ)/2 ≤ 1-x⁻¹ := by
    have u := one_div_le_one_div_of_le (show (0:ℝ) < 2 by norm_num) hx
    rw [one_div] at u
    linarith
  let t := Real.log x*d
  have ht : 0 ≤ t := mul_nonneg (Real.log_nonneg (by linarith)) pos.le
  have ue : exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have eq : x^(-1-d) = exp (-t)/x := by
    rw [show -1-d= -d-1 by ring,Real.rpow_sub hx',Real.rpow_one,
      Real.rpow_def_of_pos hx',mul_neg]
  have high : 0 < 1-x^(-1-d) := by
    rw [eq]
    exact sub_pos.mpr ((div_lt_one hx').mpr (by linarith))
  change (1-x⁻¹)⁻¹ ≤ exp (2*d*(Real.log x/x)) * (1-x^(-1-d))⁻¹
  rw [←one_div,←div_eq_mul_inv,div_le_div_iff₀ (by linarith) high,one_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by linarith))
  have aux : 1-x^(-1-d) ≤ (1-x⁻¹) + t/x := by
    rw [eq]
    have h := div_le_div_of_nonneg_right (Real.add_one_le_exp (-t)) hx'.le
    rw [add_div,neg_div,one_div] at h
    linarith
  rw [show 2*d*(Real.log x/x) = 2*(t/x) by unfold t;ring]
  have step := mul_le_mul_of_nonneg_left low (div_nonneg ht hx'.le)
  linarith

lemma euler_bound (hn : 2 ≤ n) :
    (∏ p ∈ n.factorial.primeFactors, (1-(p:ℝ)⁻¹)⁻¹) ≤ exp 4 * (1+Real.log n) := by
  let b := Real.log n
  have hb : 0 < b := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have pos := inv_pos.mpr hb
  calc
    _ ≤ ∏ p ∈ n.factorial.primeFactors,
        exp (2*b⁻¹*(Real.log p / p)) * (1-(p:ℝ)^(-1-b⁻¹))⁻¹ := by
      apply prod_le_prod₀
      · intro p hp
        have pr := (Nat.mem_primeFactors.mp hp).1
        have u : 1 < (p:ℝ) := by exact_mod_cast pr.one_lt
        exact inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀ u.le))
      intro p hp
      exact single_factor pos (Nat.mem_primeFactors.mp hp).1
    _ ≤ _ := by
      rw [prod_mul_distrib,←Real.exp_sum,←mul_sum]
      have left : exp (2*b⁻¹*(∑ p ∈ n.factorial.primeFactors, Real.log p / p)) ≤ exp 4 := by
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_left (first_sum hn)
          (show 0 ≤ 2*b⁻¹ by positivity)
        refine h.trans (le_of_eq ?_)
        change 2*b⁻¹*(2*b) = _
        field_simp
        ring
      have right := euler (n:=n) pos
      rw [inv_inv] at right
      exact (mul_le_mul_of_nonneg_left right (exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right left (by positivity))

theorem density (hn : 2 ≤ n) :
    (n.factorial:ℝ) ≤ exp 4 * (1+Real.log n) * (n.factorial.totient:ℝ) := by
  let P := ∏ p ∈ n.factorial.primeFactors, (1-(p:ℝ)⁻¹)
  have h := euler_bound hn
  rw [prod_inv_distrib] at h
  have e : (n.factorial.totient:ℝ) = (n.factorial:ℝ)*P := by
    have t := congrArg (fun r : ℚ => (r : ℝ)) (Nat.totient_eq_mul_prod_factors n.factorial)
    simpa [P] using t
  have hp : 0 < P := by
    apply prod_pos
    intro p hp
    have pr := (Nat.mem_primeFactors.mp hp).1
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast pr.one_lt))
  calc
    _ = P⁻¹*(n.factorial.totient:ℝ) := by rw [e,mul_left_comm,inv_mul_cancel₀ hp.ne',mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

end Goldbach18.Seed58
#print axioms Goldbach18.Seed58.density

