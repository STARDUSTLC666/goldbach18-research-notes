import SeedBalance57
/-! Bound the prime sum from above by using the first term in
Legendre's valuation formula. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Goldbach18.Seed58
open Finset Real
variable {a b p j k n : ℕ} {d : ℝ}

lemma floor (hp : p.Prime) (hi : p ≤ n) :
    (n:ℝ)/p ≤ 2*(n.factorial.factorization p:ℝ) := by
  have val : n/p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (show Nat.log p n < Nat.log p n + 2 by omega)]
    have t := single_le_sum (f:=fun i => n/p^i)
      (s:=Ico 1 (Nat.log p n + 2)) (fun _ _ => Nat.zero_le _)
      (show 1 ∈ Ico 1 (Nat.log p n + 2) from mem_Ico.mpr ⟨le_rfl,by omega⟩)
    simpa only [pow_one] using t
  have one : 0 < n/p := Nat.div_pos hi hp.pos
  have hi' := Nat.le_mul_of_pos_right p one
  have xs := Nat.div_add_mod n p
  have rm := Nat.mod_lt n hp.pos
  have le : n ≤ 2*(n.factorial.factorization p)*p := by
    rw [mul_right_comm 2,Nat.mul_assoc]
    have := Nat.mul_le_mul_left p val
    omega
  exact (div_le_iff₀ (show (0:ℝ)<p by exact_mod_cast hp.pos)).mpr (by exact_mod_cast le)

lemma log_identity (pos : 0 < n) :
    Real.log n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p := by
  have eq : (n:ℝ) = ∏ p ∈ n.primeFactors, (p:ℝ)^(n.factorization p) := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization pos.ne'
  rw [eq,Real.log_prod]
  · simp only [Real.log_pow]
  intro p hp
  have pp := (Nat.mem_primeFactors.mp hp).1.pos
  positivity

theorem first_sum (hn : 2 ≤ n) :
    (∑ p ∈ n.factorial.primeFactors, Real.log p / p) ≤ 2*Real.log n := by
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h : Real.log n.factorial ≤ (n:ℝ)*Real.log n := by
    rw [←Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow n)
  apply le_of_mul_le_mul_left _ pos
  rw [Finset.mul_sum,show (n:ℝ)*(2*Real.log n) = 2*((n:ℝ)*Real.log n) by ring]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
  rw [log_identity (Nat.factorial_pos _),Finset.mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
  have b := floor pr (pr.dvd_factorial.mp dv)
  have t := mul_le_mul_of_nonneg_right b (Real.log_nonneg
    (show (1:ℝ) ≤ p by exact_mod_cast pr.one_lt.le))
  convert t using 1 <;> ring

end Goldbach18.Seed58
#print axioms Goldbach18.Seed58.first_sum

