import SeedExact56
/-! Explicit base-k logarithms for bounded multiplicity of crossing lists. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Goldbach18.Seed56
open Cross49
variable {k n q R r : ℕ} {M : Machine k} {o z : Fin k}

theorem alphabet (v : Valid M o z) : 2≤k := by
  obtain ⟨_,x,_,_,_,h,_⟩ := Seed54.boundary v (p:=2) (q:=2) le_rfl le_rfl
  by_contra! lt
  have eq : x.1=z := Fin.ext (by omega)
  exact h false (by rw [eq];exact v.halt)

theorem deficit_four (hk : 4≤k) (t : ℕ) : 2*deficit k t+(t+1) ≤ k^t := by
  induction t with
  | zero => simp [deficit]
  | succ t ih =>
    rw [deficit_succ,pow_succ]
    have e := Nat.mul_le_mul_right (t+1) hk
    have m := Nat.mul_le_mul_left k ih
    nlinarith

theorem Keys.general_rate (h : Keys k R q n) (o : Fin k)
    (hk : 2≤k) (hr : 0<r) (budget : R*r≤2*q) :
    q*Nat.log k r ≤ n+3*q := by
  let l := Nat.log k r
  have pow : k^l ≤ r := Nat.pow_log_le_self _ hr.ne'
  change q*l ≤ _
  by_cases small : l<2
  · have := Nat.mul_le_mul_left q small.le
    omega
  obtain ⟨t,e⟩ := Nat.exists_eq_add_of_le (show 2≤l by omega)
  rw [e,pow_add] at pow
  rw [e,Nat.mul_add]
  have upper : 2*deficit k t ≤ r := by
    have lo := deficit_le hk t
    have e' := Nat.mul_le_mul_right (k^t) (Nat.pow_le_pow_left hk 2)
    omega
  have final : 2*(R*deficit k t) ≤ 2*q := by
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left R upper).trans budget
  have raw := h.exact_cost o t
  omega

theorem Keys.four_rate (h : Keys k R q n) (o : Fin k)
    (hk : 4≤k) (hr : 0<r) (budget : R*r≤2*q) :
    q*Nat.log k r ≤ n+q := by
  have upper : 2*deficit k (Nat.log k r) ≤ r :=
    (Nat.le_add_right _ _).trans ((deficit_four hk _).trans (Nat.pow_log_le_self _ hr.ne'))
  have final : 2*(R*deficit k (Nat.log k r)) ≤ 2*q := by
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left R upper).trans budget
  have raw := h.exact_cost o (Nat.log k r)
  omega

theorem Keys.rate (h : Keys k R q n) (o : Fin k)
    (hk : 2≤k) (hr : 0<r) (budget : 4≤r → R*r≤2*q) :
    q*Nat.log k r ≤ n+(if 4≤k then q else 3*q) := by
  by_cases hi : 4≤r
  · split
    · exact h.four_rate o (by assumption) hr (budget hi)
    exact h.general_rate o hk hr (budget hi)
  have p := Nat.pow_le_pow_left hk 2
  have low : Nat.log k r < 2 := Nat.log_lt_of_lt_pow hr.ne' (by omega)
  have := Nat.mul_le_mul_left q (show Nat.log k r ≤ 1 by omega)
  split <;> omega

theorem budget_min (hq : 2≤q) (bad : ¬q.Prime) (u : 4≤q.minFac) :
    (q/q.minFac+4)*q.minFac ≤ 2*q := by
  have a := Nat.minFac_le_div (by omega : 0<q) bad
  have b := Nat.mul_le_mul_right q.minFac (u.trans a)
  rw [Nat.add_mul,Nat.div_mul_cancel (Nat.minFac_dvd q)]
  rw [Nat.div_mul_cancel (Nat.minFac_dvd q)] at b
  omega

end Goldbach18.Seed56
#print axioms Goldbach18.Seed56.alphabet
#print axioms Goldbach18.Seed56.Keys.rate
#print axioms Goldbach18.Seed56.budget_min
