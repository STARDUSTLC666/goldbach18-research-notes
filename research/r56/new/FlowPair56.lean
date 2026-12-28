import SeedClock54
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Goldbach18.Rise56
open Cross49 Seed54
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b t i j : ℕ} {x y d : Config k}

/-- Starting anywhere in a row, there is an actual path to its
output or a positive time path to the beginning of the next row. -/
theorem row (v : Valid M o z) (hp : 1≤p) (hq : 2≤q) :
    reaches M (pair o p q) (output z (p+q)) ∨
    reaches M (pair o p q) (pair o (p+q) 2) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    rcases hp.eq_or_lt with h|h
    · subst p
      rw [Nat.add_comm 1 q]
      exact .inl (v.units q hq)
    by_cases g : p.Prime ∧ q.Prime
    · exact .inr ((v.updates p q h hq).1 g)
    have f := (v.updates p q h hq).2 g
    have w := ih (p-1) (by omega) (q:=q+1) (by omega) (by omega)
    rw [show p-1+(q+1)=p+q by omega] at w
    exact w.imp f.trans f.trans

theorem horizon (v : Valid M o z) (hp : 1≤p) (hq : 2≤q) (w : ℕ) :
    (∃ u≤w, reaches M (pair o p q) (output z (p+q+2*u))) ∨
    reaches M (pair o p q) (pair o (p+q+2*w) 2) := by
  induction w with
  | zero =>
    rcases row v hp hq with h|h
    · exact .inl ⟨0,le_rfl,h⟩
    exact .inr h
  | succ w ih =>
    rcases ih with ⟨u,l,h⟩|h
    · exact .inl ⟨u,by omega,h⟩
    rcases row v (p:=p+q+2*w) (by omega) (q:=2) le_rfl with g|g
    · exact .inl ⟨w+1,le_rfl,by rw [show p+q+2*(w+1)=p+q+2*w+2 by omega];exact h.trans g⟩
    exact .inr (by rw [show p+q+2*(w+1)=p+q+2*w+2 by omega];exact h.trans g)

lemma shorten (old : run M x i=some y) (new : run M x j=some y) (l : i<j)
    (h : run M x t=some d) (u : j≤t) : ∃ r<t, run M x r=some d := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le u
  rw [run_add,new] at h
  exact ⟨i+r,by omega,by rw [run_add,old];exact h⟩

/-- Even a repeated intermediate configuration would bound all
first hitting times by j-1, which conflicts with the row horizon. -/
theorem no_return (v : Valid M o z) (hp : 1≤p) (hq : 2≤q)
    (old : run M (pair o p q) i=some y)
    (new : run M (pair o p q) j=some y) (l : i<j) : False := by
  classical
  rcases horizon v hp hq j with ⟨u,_,t,_,h⟩|⟨t,_,h⟩
  · obtain ⟨_,e,_⟩ := after (v.stops _) h new
    obtain ⟨r,m,g⟩ := shorten old new l h (by omega)
    have := (Seed54.same v h g).1
    omega
  have hit : ∃ n, run M (pair o p q) n=some (pair o (p+q+2*j) 2) := ⟨t,h⟩
  have f := Nat.find_spec hit
  have := Last.limit f (end_pair _ _ _) (by omega) (end_pair _ _ _)
  obtain ⟨r,m,g⟩ := shorten old new l f (by omega)
  exact m.not_ge (Nat.find_min' hit g)

theorem unique_time (v : Valid M o z) (hp : 1≤p) (hq : 2≤q)
    (old : run M (pair o p q) i=some y)
    (new : run M (pair o p q) j=some y) : i=j :=
  le_antisymm (le_of_not_gt (no_return v hp hq new old))
    (le_of_not_gt (no_return v hp hq old new))

theorem no_loop (v : Cross49.Valid M o z) (hp : 1≤p) (hq : 2≤q) :
    ¬reaches M (pair o p q) (pair o p q) := by
  rintro ⟨n,a,r⟩
  exact no_return v hp hq (i:=0) rfl r a

end Goldbach18.Rise56
#print axioms Goldbach18.Rise56.row
#print axioms Goldbach18.Rise56.horizon
#print axioms Goldbach18.Rise56.shorten
#print axioms Goldbach18.Rise56.no_return
#print axioms Goldbach18.Rise56.unique_time
#print axioms Goldbach18.Rise56.no_loop
