import SeedRay59
/-! Finite transits that are shorter than the retained right prefix
can be read as exact transits on infinite streams. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Goldbach18.Seed60
open Twin33 Seed54 Cross49 Rise56 Seed59 Unit50
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n t u : ℕ}
  {x y : Config k} {i j : ℤ}


theorem carry (g : run M (pair o p q) n = some (pair o a b))
    (eq : p+q=a+b) (small : n ≤ p+q+2) :
    run M (stream o p) n = some (stream o a) := by
  obtain ⟨y,h⟩ := Seed59.lift (x:=stream o p) (r:=p+q+2)
    (by rw [finite];exact g) (by omega)
  obtain ⟨i,lo,hi,trans⟩ := transfer h
  have matching (d : ℕ) :
      cut y ((p:ℤ)+(q+d:ℕ)+2-i)=cut (stream o a) ((a:ℤ)+(b+d:ℕ)+2) := by
    have f := trans ((p:ℤ)+(q+d:ℕ)+2) (by omega)
    have w := smooth g (end_pair _ _ _) (end_pair _ _ _) (by omega) (by omega) d
    rw [Seed54.append,Seed54.append] at w
    rw [finite,w] at f
    rw [finite]
    exact Option.some.inj f.symm
  rw [h]
  apply congrArg some
  have st := congrArg Prod.fst (matching 0)
  refine Prod.ext st ?_
  funext j
  let d := j.toNat+i.toNat
  have m := congrFun (congrArg Prod.snd (matching d)) j
  exact (show (cut y ((p:ℤ)+(q+d:ℕ)+2-i)).2 j=y.2 j from
    ite_eq_left (by unfold d;omega)).symm.trans (m.trans (ite_eq_left (by unfold d;omega)))

theorem tariff (v : Valid M o z) (ha : 1 ≤ a) (hq : 2 ≤ q)
    (le : a ≤ p) (eq : p+q=a+b) (quiet : Quiet p q) :
    ∃ m, run M (pair o p q) m=some (pair o a b) ∧ (p-a)*(p+a+3) ≤ m := by
  induction p generalizing q with
  | zero => omega
  | succ p ih =>
    rcases eq_or_lt_of_le le with rfl|l
    · have e : b=q := by omega
      subst b
      exact ⟨0,rfl,by simp⟩
    have bad : ¬((p+1).Prime ∧ q.Prime) := by
      rintro ⟨pr,h⟩
      exact quiet _ le_rfl pr (by rwa [show p+1+q-(p+1)=q by omega])
    obtain ⟨t,_,g⟩ := (v.updates (p+1) q (by omega) hq).2 bad
    have c := changed g (by omega) (by omega)
    obtain ⟨m,h,low⟩ := ih (q:=q+1) (by omega) (by omega) (by omega)
      (lower_quiet quiet (by omega) (by omega))
    refine ⟨t+m,by rw [run_add,g];exact h,?_⟩
    have id : (p+1-a)*(p+1+a+3)=(p-a)*(p+a+3)+(2*(p+1)+2) := by
      obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ p by omega)
      rw [Nat.add_sub_cancel_left, Nat.add_assoc a, Nat.add_sub_cancel_left]
      ring
    omega

end Goldbach18.Seed60
#print axioms Goldbach18.Seed60.carry
#print axioms Goldbach18.Seed60.tariff
