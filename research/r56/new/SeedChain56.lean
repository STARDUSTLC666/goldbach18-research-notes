import SeedUpdate56
/-! For an interval of successful decrements, add the logarithmic
excess over each previous linear bound, without charging unit time. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Goldbach18.Seed56
open Cross49 Seed54 Finset
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n r : ℕ}

def extra (k N i : ℕ) :=
  if i.Prime then
    let q := N-i
    q*Nat.log k q.minFac - (if 4≤k then q else 3*q) - (2*N+5)
  else 0

theorem single (v : Valid M o z) (hp : 2≤p) (hq : 2≤q)
    (quiet : Quiet p q) :
    ∃ n, run M (pair o p q) n=some (pair o (p-1) (q+1)) ∧
      2*p+2+(if p.Prime then 2*q+3 else 0)+extra k (p+q) p ≤ n := by
  have bad : ¬(p.Prime ∧ q.Prime) := by
    rintro ⟨pr,h⟩
    exact quiet p le_rfl pr (by rwa [show p+q-p=q by omega])
  obtain ⟨n,pos,g⟩ := (v.updates p q hp hq).2 bad
  refine ⟨n,g,?_⟩
  by_cases pr : p.Prime
  · have basic := prime_step v pr hq (by omega) (by omega) pos g
    have high := prime_descent v pr hq (fun h => bad ⟨pr,h⟩)
      (by omega) (by omega) (by omega) (by omega) g
    simp only [extra,ite_eq_left pr,show p+q-p=q by omega]
    omega
  simp only [extra,ite_eq_right pr,Nat.add_zero]
  exact changed g (by omega) (by omega)

theorem add_cost (v : Valid M o z) (ha : 1≤a) (hq : 2≤q) (le : a≤p)
    (sum : p+q=a+b) (quiet : Quiet p q) :
    ∃ n, run M (pair o p q) n=some (pair o a b) ∧
      charge p q + ∑ i ∈ Ioc a p, extra k (p+q) i ≤ charge a b + n := by
  induction p generalizing q with
  | zero => omega
  | succ p ih =>
    rcases eq_or_lt_of_le le with e|e
    · subst a
      have beq : b=q := by omega
      subst b
      exact ⟨0,rfl,by simp⟩
    obtain ⟨t,g,paid⟩ := single v (p:=p+1) (by omega) hq quiet
    obtain ⟨n,u,rest⟩ := ih (q:=q+1) (by omega) (by omega) (by omega)
      (lower_quiet quiet (by omega) (by omega))
    refine ⟨t+n,by rw [run_add,g];exact u,?_⟩
    have split : Ioc a (p+1) = insert (p+1) (Ioc a p) := by
      ext i
      simp only [mem_Ioc,mem_insert]
      omega
    rw [charge_next (by omega),split,sum_insert (by simp)]
    rw [show p+(q+1)=p+1+q by omega] at rest
    omega

theorem chain (v : Valid M o z) (ha : 1≤a) (hq : 2≤q) (le : a≤p)
    (sum : p+q=a+b) (quiet : Quiet a b)
    (g : run M (pair o p q) n=some (pair o a b)) :
    charge p q + ∑ i ∈ Ioc a p, extra k (p+q) i ≤ charge a b + n := by
  obtain ⟨t,u⟩ := terminal v quiet ha (by omega)
  have full : run M (pair o p q) (n+t)=some (output z (p+q)) := by
    rw [run_add,g,sum];exact u
  obtain ⟨m,d,c⟩ := add_cost v ha hq le sum (must_quiet v (by omega) hq full)
  have full' : run M (pair o p q) (m+t)=some (output z (p+q)) := by
    rw [run_add,d,sum];exact u
  have := (same v full full').1
  omega

theorem to_unit (v : Valid M o z) (hp : 1≤p) (hq : 2≤q)
    (g : run M (pair o p q) n=some (pair o 1 (p+q-1))) :
    charge p q + ∑ i ∈ Ioc 1 p, extra k (p+q) i ≤ n := by
  have c := chain v le_rfl hq hp (by omega)
    (fun i l pi => by have := pi.two_le;omega) g
  have e : charge 1 (p+q-1)=0 := by simp [charge,show Nat.primeCounting 1=0 by decide]
  rwa [e,zero_add] at c

end Goldbach18.Seed56
#print axioms Goldbach18.Seed56.add_cost
#print axioms Goldbach18.Seed56.chain
#print axioms Goldbach18.Seed56.to_unit
