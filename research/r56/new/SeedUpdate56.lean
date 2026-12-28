import SeedRate56
/-! Superlinear bounds for the required update itself. The cost of
the subsequent unit computation is never charged to this path. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Goldbach18.Seed56
open Cross49
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n r d : ℕ}

theorem Family.min (h : Family M o p q a b d) (v : Valid M o z)
    (hp : 1≤p) (hq : 2≤q) (ha : 1≤a) (hb : 2≤b) (sum : p+q=a+b)
    (hd : 0<d) (lo : a<r) (hi : r≤p) (pr : r.Prime) :
    (p+q-r).minFac ≤ d := by
  have bad := h.common v hp hq ha hb sum hd lo hi pr
  have pos : 0<(p+q-r).gcd d := Nat.gcd_pos_of_pos_right _ hd
  have ne : (p+q-r).gcd d≠1 := bad
  exact (Nat.minFac_le_of_dvd (show 2≤(p+q-r).gcd d by omega)
    (Nat.gcd_dvd_left _ _)).trans (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _))

theorem prime_keys (v : Valid M o z) (hp : p.Prime) (hq : 2≤q)
    (ha : 1≤a) (hb : 2≤b) (drop : a<p) (sum : p+q=a+b)
    (g : run M (pair o p q) n=some (pair o a b)) :
    Nonempty (Keys k (q/q.minFac+4) q n) := by
  apply grouped v hp.one_lt.le hq hb sum g (Nat.minFac_pos _)
  intro d pos small h
  have le := h.min v hp.one_lt.le hq ha hb sum pos drop le_rfl hp
  rw [show p+q-p=q by omega] at le
  omega

theorem prime_descent (v : Valid M o z) (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime)
    (ha : 1≤a) (hb : 2≤b) (drop : a<p) (sum : p+q=a+b)
    (g : run M (pair o p q) n=some (pair o a b)) :
    q*Nat.log k q.minFac ≤ n+(if 4≤k then q else 3*q) := by
  obtain ⟨h⟩ := prime_keys v hp hq ha hb drop sum g
  exact h.rate o (alphabet v) (Nat.minFac_pos _) (budget_min hq bad)

theorem update (v : Valid M o z) (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) :
    ∃ n, 0<n ∧ run M (pair o p q) n=some (pair o (p-1) (q+1)) ∧
      q*Nat.log k q.minFac ≤ n+(if 4≤k then q else 3*q) := by
  obtain ⟨n,pos,g⟩ := (v.updates p q hp.two_le hq).2 (fun t => bad t.2)
  have h := hp.two_le
  exact ⟨n,pos,g,prime_descent v hp hq bad (by omega) (by omega) (by omega) (by omega) g⟩

theorem square (v : Valid M o z) (hp : p.Prime) (hr : r.Prime) :
    ∃ n, 0<n ∧ run M (pair o p (r^2)) n=some (pair o (p-1) (r^2+1)) ∧
      r^2*Nat.log k r ≤ n+(if 4≤k then r^2 else 3*r^2) := by
  have big := hr.two_le
  have lt : r<r^2 := by nlinarith
  have e := hr.pow_minFac (by decide : 2≠0)
  have hq : 2≤r^2 := by omega
  simpa only [e] using update v hp hq (fun t => lt.ne (e.symm.trans t.minFac_eq))

theorem two (v : Valid M o z) (hr : r.Prime) :
    ∃ n, 0<n ∧ run M (pair o 2 (r^2)) n=some (pair o 1 (r^2+1)) ∧
      r^2*Nat.log k r ≤ n+(if 4≤k then r^2 else 3*r^2) :=
  square v Nat.prime_two hr

theorem unbounded (v : Valid M o z) (hp : p.Prime) (C B : ℕ) :
    ∃ q, B<q ∧ 2≤q ∧ ¬q.Prime ∧ reaches M (pair o p q) (pair o (p-1) (q+1)) ∧
      ∀ n, run M (pair o p q) n=some (pair o (p-1) (q+1)) → C*q<n := by
  obtain ⟨r,high,hr⟩ := Nat.exists_infinite_primes (B+k^(C+4))
  have big := hr.two_le
  have h := hp.two_le
  have lt : r<r^2 := by nlinarith
  have e := hr.pow_minFac (by decide : 2≠0)
  have bad : ¬(r^2).Prime := fun t => lt.ne (e.symm.trans t.minFac_eq)
  have hq : 2≤r^2 := by omega
  refine ⟨r^2,by omega,hq,bad,(v.updates p _ h hq).2 (fun u => bad u.2),?_⟩
  intro n hit
  have cost := prime_descent v hp hq bad (by omega) (by omega) (by omega) (by omega) hit
  rw [e] at cost
  have lo := Nat.le_log_of_pow_le (alphabet v) (by omega : k^(C+4)≤r)
  have b := Nat.mul_le_mul_left (r^2) lo
  rw [Nat.mul_add,Nat.mul_comm (r^2) C] at b
  split at cost <;> omega

end Goldbach18.Seed56
#print axioms Goldbach18.Seed56.prime_descent
#print axioms Goldbach18.Seed56.update
#print axioms Goldbach18.Seed56.two
#print axioms Goldbach18.Seed56.unbounded
