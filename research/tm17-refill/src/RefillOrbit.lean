import RefillGrowth
/-! The finite-prefix argument follows ResetDOrbit (Apache-2.0).
Here the marked cells escape toward the left. -/
set_option autoImplicit false
namespace TM17.Refill

private theorem marker (n : ℕ) :
    (view (row n [] [])).2 (.negSucc (n-2-2+1))=true := by
  let i := n-2-2+1
  change (rep false i (true::true::false::false::[]))[i]?.getD false=true
  exact (read_rep _ _ _ _).mpr (.inr ⟨le_rfl,by rw [Nat.sub_self];rfl⟩)

private theorem lightCone {M : Machine 17} {x : Config 17} {j : ℕ}
    (hit : run M (blank 0) j=some x) (k : ℤ) (far : k< -(j:ℤ)) : x.2 k=false := by
  induction j generalizing x k with
  | zero =>
    rw [←Option.some.inj hit]
    rfl
  | succ j ih =>
    change (run M (blank 0) j).bind (step M)=some x at hit
    obtain ⟨y,before,last⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨w,d,s⟩,_,rfl⟩ := Option.map_eq_some_iff.mp last
    change (if k+(if d then (1:ℤ) else -1)=0 then w else
      y.2 (k+(if d then 1 else -1)))=false
    cases d <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
      rw [ite_eq_right (by omega)] <;> apply ih before <;> omega

private theorem finiteOrbit {M : Machine 17} {x : Config 17} {i j : ℕ}
    (lt : i<j) (eq : run M x i=run M x j) (t : ℕ) :
    ∃ u, u<j ∧ run M x t=run M x u := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases early : t<j
    · exact ⟨t,early,rfl⟩
    rw [show t=j+(t-j) by omega,run_add,←eq,←run_add]
    exact ih (i+(t-j)) (by omega)

theorem nonrepeating (i j : ℕ) (lt : i<j) :
    run machine (blank 0) i ≠ run machine (blank 0) j := by
  intro eq
  obtain ⟨n,t,lo,_,_,_,g⟩ := unbounded j
  obtain ⟨u,le,earlier⟩ := finiteOrbit lt eq t
  rw [g] at earlier
  have no := lightCone earlier.symm (.negSucc (n-2-2+1)) (by omega)
  rw [marker] at no
  contradiction

end TM17.Refill
#print axioms TM17.Refill.nonrepeating
