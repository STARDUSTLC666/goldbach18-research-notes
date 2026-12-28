import SeedUpdate56
/-! A short direct inequality with no additive loss for actual updates.
We also keep the exact alphabet-dependent error term of the word count. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Goldbach18.Seed56
open Cross49
variable {k n p q R r : ℕ} {M : Machine k} {o z : Fin k}

/-- The elementary finite sum of the short-word deficits. -/
theorem deficit_exact (hk : 1≤k) (t : ℕ) :
    (k-1)^2*deficit k t + k + t*(k-1) = k^(t+1) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hk
  induction t with
  | zero => simp [deficit]
  | succ t ih =>
    rw [deficit_succ,pow_succ _ (t+1),←ih]
    rw [show 1+u-1=u by omega]
    ring

theorem Keys.weighted (h : Keys k R q n) (o : Fin k) (t : ℕ) :
    (k-1)^2*(q*t) + R*(k+t*(k-1)) ≤ (k-1)^2*n + R*k^(t+1) := by
  have hk : 1≤k := by have := o.isLt;omega
  have raw := Nat.mul_le_mul_left ((k-1)^2) (h.exact_cost o t)
  rw [←deficit_exact hk]
  nlinarith

theorem Keys.half (h : Keys k R q n) (o : Fin k)
    (hk : 2≤k) (hr : 0<r) (budget : 8≤r → 2*(R*r) ≤ 3*q) (basic : 2*q≤n) :
    q*Nat.log k r ≤ 2*n := by
  let l := Nat.log k r
  have pow : k^l ≤ r := Nat.pow_log_le_self _ hr.ne'
  change q*l ≤ _
  by_cases low : l≤4
  · have := Nat.mul_le_mul_left q low
    omega
  have g : 8≤r := by
    have le := Nat.pow_le_pow_right (by omega : 0<k) (by omega : 3≤l)
    have := Nat.pow_le_pow_left hk 3
    omega
  obtain ⟨t,e⟩ := Nat.exists_eq_add_of_le (show 1≤l by omega)
  rw [e,pow_add,pow_one] at pow
  have bound : deficit k t ≤ r := by
    have raw := deficit_le hk t
    have b := Nat.mul_le_mul_right (k^t) hk
    omega
  have scaled := (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left R bound)).trans (budget g)
  have min := Nat.mul_le_mul_left q (show 5≤l by omega)
  have cost := h.exact_cost o t
  rw [e,Nat.mul_add,Nat.mul_one] at min ⊢
  omega

theorem half_update (v : Valid M o z) (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime)
    (hn : 0<n) (g : run M (pair o p q) n=some (pair o (p-1) (q+1))) :
    q*Nat.log k q.minFac ≤ 2*n := by
  have hi := hp.two_le
  obtain ⟨h⟩ := prime_keys v hp hq (by omega) (by omega) (by omega) (by omega) g
  have bound := Seed54.prime_step v hp hq (by omega) (by omega) hn g
  apply h.half o (alphabet v) (Nat.minFac_pos q) _ (by omega)
  intro big
  have t := Nat.minFac_le_div (by omega : 0<q) bad
  have b := Nat.mul_le_mul_right q.minFac (big.trans t)
  rw [Nat.div_mul_cancel (Nat.minFac_dvd q)] at b
  rw [Nat.add_mul,Nat.div_mul_cancel (Nat.minFac_dvd q)]
  omega

theorem two_sharp (v : Valid M o z) (hr : r.Prime)
    (g : run M (pair o 2 (r^2)) n=some (pair o 1 (r^2+1))) :
    r^2 * Nat.log k r ≤ 2*n ∧
    (k-1)^2*(r^2*Nat.log k r) + (r+4)*(k+Nat.log k r*(k-1)) ≤
      (k-1)^2*n + (r+4)*k^(Nat.log k r+1) := by
  have big := hr.two_le
  have lt : r<r^2 := by nlinarith
  have e := hr.pow_minFac (by decide : 2≠0)
  have hq : 2≤r^2 := by omega
  have bad : ¬(r^2).Prime := fun t => lt.ne (e.symm.trans t.minFac_eq)
  have ne : 0<n := by
    by_contra! zero
    rw [show n=0 by omega] at g
    have w := congrFun (congrArg Prod.snd (Option.some.inj g)) 2
    exact Bool.false_ne_true w.symm
  constructor
  · simpa only [e] using half_update v Nat.prime_two hq bad ne g
  obtain ⟨h⟩ := prime_keys v Nat.prime_two hq le_rfl (by omega) (by omega) (by omega) g
  have u : r^2/r = r := by rw [sq,Nat.mul_div_cancel _ hr.pos]
  simpa only [e,u] using h.weighted o (Nat.log k r)

end Goldbach18.Seed56
#print axioms Goldbach18.Seed56.Keys.weighted
#print axioms Goldbach18.Seed56.half_update
#print axioms Goldbach18.Seed56.two_sharp
