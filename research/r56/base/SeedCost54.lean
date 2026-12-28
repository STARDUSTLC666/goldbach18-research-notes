import SeedSkip54
/-! Space-time costs of end-marker visits and ordinary decrements. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Goldbach18.Seed54
open Twin33 Cross48 Cross49 Unit50
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n : ℕ}
    {x y : Config k} {i r d : ℤ}

theorem Last.limit (g : run M x n = some y) (a : Last x r) (hr : 0 ≤ r)
    (h : Last y d) : d ≤ r+n := by
  by_contra! lt
  exact Bool.false_ne_true ((growth g r hr a.2 d lt).symm.trans h.1)

theorem Cut.cost (g : Cut M x r n y) (a : Last x r) (h : Last y d) :
    r+d ≤ (n:ℤ) := by
  obtain ⟨t,w,j,u,e,f⟩ := g
  have tail : Last w 0 := by
    constructor
    · rw [u.side 0 le_rfl,zero_add]
      exact a.1
    intro i hi
    rw [u.side i (by omega)]
    exact a.2 _ (by omega)
  have := Last.limit f tail le_rfl h
  obtain ⟨v,ht⟩ := u.cost
  omega

/-- If a cell closer than the final one changed, a forward trip there
    and a return to the final alignment must both fit into the time. -/
theorem untouched (g : run M x n = some y) (a : Last x r) (b : Last y d)
    (hi : 0 ≤ i) (ir : i ≤ r) (fast : (n:ℤ) < i+(i-r+d)) :
    x.2 i = y.2 (i-r+d) := by
  induction n generalizing x r i with
  | zero =>
    have e := Option.some.inj g
    subst x
    rw [a.unique b,show i-d+d=i by omega]
  | succ n ih =>
    obtain ⟨u,v,s,_,g1⟩ := Twin33.peel g
    have bd := dir_bound v
    have low := Last.limit g a (by omega) b
    have pos : 0 < i := by omega
    have tail : Last (move x u (dir v) s) (r-dir v) := by
      constructor
      · simp [move,show r≠0 by omega,a.1]
      intro j hj
      simp [move,show j+dir v≠0 by omega,a.2 _ (by omega : r < j+dir v)]
    have eq := ih g1 tail (by omega : 0 ≤ i-dir v) (by omega) (by omega)
    rw [show i-dir v-(r-dir v)+d=i-r+d by omega] at eq
    simpa [move,show i≠0 by omega] using eq

theorem changed (g : run M (pair o p q) n = some (pair o a b))
    (eq : p+q=a+b) (ne : a≠p) : 2*p+2 ≤ n := by
  by_contra! h
  have e := untouched g (end_pair _ _ _) (end_pair _ _ _)
    (by omega : 0 ≤ (p:ℤ)+1) (by omega) (by omega)
  have zero : (pair o p q).2 (p+1)=false := by apply decide_eq_false;omega
  have one : (pair o a b).2 ((p:ℤ)+1-(p+q+2)+(a+b+2))=true := by
    apply decide_eq_true
    omega
  exact Bool.false_ne_true (zero.symm.trans (e.trans one))

theorem long (v : Valid M o z) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (ha : 1 ≤ a) (hb : 2 ≤ b) (hn : 0 < n)
    (g : run M (pair o p q) n = some (pair o a b)) (no : ¬Skip p q a b) :
    p+q+a+b+4 ≤ n := by
  have := (must_cut v hp hq ha hb hn g no).cost (end_pair _ _ _) (end_pair _ _ _)
  omega

theorem work (v : Valid M o z) (hp : 2 ≤ p) (hq : 2 ≤ q) (hn : 0 < n)
    (g : run M (pair o p q) n = some (pair o (p-1) (q+1))) :
    2*p+2 + (if p.Prime then 2*q+2 else 0) ≤ n := by
  split
  · rename_i pr
    have := (first_prime v pr hq (by omega) (by omega) hn g).cost
      (end_pair _ _ _) (end_pair _ _ _)
    omega
  exact changed g (by omega) (by omega)

theorem grows (v : Valid M o z) (hp : 1 ≤ p) (hq : 2 ≤ q) (hn : 0 < n)
    (g : run M (pair o p q) n = some (pair o (p+q) 2)) :
    2*(p+q)+6 ≤ n := by
  have := long v hp hq (by omega) le_rfl hn g (fun h => by have := h.1;omega)
  omega

end Goldbach18.Seed54
#print axioms Goldbach18.Seed54.long
#print axioms Goldbach18.Seed54.work
#print axioms Goldbach18.Seed54.grows
