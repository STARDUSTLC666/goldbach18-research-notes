import SeedTrajectory58
import SeedMean58
/-! On rows divisible by the period, a coprimality test on one
coordinate implies the same test on the other coordinate. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Goldbach18.Seed58
open Seed57 Seed54 Seed55 Seed56 Rise56 Cross49 Finset
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n d u v : ℕ}
  {x y : A k} {L : Logs k} {i j : ℤ} {c : Zone}

variable {m N H W J : ℕ}

lemma reflect (dv : W ∣ N) (le : p ≤ N) (cp : W.Coprime p) :
    W.Coprime (N-p) := by
  apply Nat.coprime_of_dvd
  intro f pr dw dq
  have e : f ∣ p := by
    have u := Nat.dvd_sub (dw.trans dv) dq
    rwa [show N-(N-p)=p by omega] at u
  exact pr.coprime_iff_not_dvd.mp (cp.of_dvd_left dw) e

lemma levels_two (hk : 2 ≤ k) (hp : 2 ≤ p) (high : p+2 ≤ N)
    (dv : (k^J).factorial ∣ N) :
    (∑ j ∈ range J, level k j p) ≤ weightAt k N p := by
  let S := (range J).filter fun j => (k^(j+1)).factorial.Coprime p
  have sub : S ⊆ range (weightAt k N p) := by
    intro j hj
    obtain ⟨l,c⟩ := mem_filter.mp hj
    have dv' := (Nat.factorial_dvd_factorial
      (Nat.pow_le_pow_right (by omega : 0 < k) (mem_range.mp l))).trans dv
    have cp := reflect dv' (by omega) c
    have hi := Seed57.rough hp c.symm
    have lo := Seed57.rough (by omega) cp.symm
    apply mem_range.mpr
    exact Nat.le_log_of_pow_le hk (le_min hi.le lo.le)
  have le := card_le_card sub
  rw [card_range] at le
  simp only [level,test]
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact le

theorem layers (hk : 2 ≤ k) (ha : 1 ≤ a) (high : a+m+2 ≤ N)
    (dv : (k^J).factorial ∣ N) :
    (∑ j ∈ range J, ∑ i ∈ range m, level k j (a+1+i)) ≤ totalWeight k N a m := by
  rw [Finset.sum_comm]
  apply sum_le_sum
  intro i hi
  have := mem_range.mp hi
  exact levels_two hk (by omega) (by omega) dv

end Goldbach18.Seed58
#print axioms Goldbach18.Seed58.layers

