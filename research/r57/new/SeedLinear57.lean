import SeedKeys57
/-! An arbitrary multiple of the full input span can be exceeded by
one required decrement even with equal composite arguments. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Goldbach18.Seed57
open Seed56 Cross49
variable {k : ℕ} {M : Machine k} {o z : Fin k}

theorem no_linear (v : Valid M o z) (A B : ℕ) :
    ∃ p, 2 ≤ p ∧ B < p ∧ ¬ p.Prime ∧
      (∃ n, run M (pair o p p) n=some (pair o (p-1) (p+1))) ∧
      ∀ n, run M (pair o p p) n=some (pair o (p-1) (p+1)) → A*(2*p+3) < n := by
  obtain ⟨r,l,pr⟩ := Nat.exists_infinite_primes (k^(4*A+5)+B)
  have hi := pr.two_le
  have lt : r < r^2 := by nlinarith
  have e := pr.pow_minFac (by decide : 2≠0)
  have np : ¬(r^2).Prime := fun t => lt.ne (e.symm.trans t.minFac_eq)
  obtain ⟨t,_,g,price⟩ := equal_squares v pr
  refine ⟨r^2,by omega,by omega,np,⟨t,g⟩,?_⟩
  intro n run'
  have tm := Rise56.unique_time v (by omega) (by omega) g run'
  have le : 4*A+5 ≤ Nat.log k r := Nat.le_log_of_pow_le (alphabet v) (by omega)
  have cost := Nat.mul_le_mul_left (r^2) le
  rw [show r^2*(4*A+5)=A*(4*r^2)+5*r^2 by ring] at cost
  have := Nat.mul_le_mul_left A (show 2*r^2+3 ≤ 4*r^2 by omega)
  split at price <;> omega

end Goldbach18.Seed57
#print axioms Goldbach18.Seed57.no_linear

