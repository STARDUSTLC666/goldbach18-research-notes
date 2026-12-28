import ResetDGrowth
/-! # Neither stopping nor repeating on the blank tape

The infinitely many displays have marked cells at unbounded distances
to the right. Any repeated configuration would imply that every visible
configuration already occurs in a fixed finite prefix.
-/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace TM17.ResetD
variable (o : Slots)

theorem pairForever (t : ℕ) : ∃ y, run (table o) (pair 4 2) t=some y := by
  have path := atClock o t
  rw [←Nat.add_sub_of_le (clock_gt t).le, run_add] at path
  obtain ⟨y,h,_⟩ := Option.bind_eq_some_iff.mp path
  exact ⟨y,h⟩

theorem forever (t : ℕ) : ∃ y, run (table o) (blank 3) t=some y := by
  have path := fromBlank o t
  have := clock_gt t
  rw [←Nat.add_sub_of_le (by omega : t≤87+clock t),run_add] at path
  obtain ⟨y,h,_⟩ := Option.bind_eq_some_iff.mp path
  exact ⟨y,h⟩

private theorem marked (m : ℕ) (r : Bits) :
    (words m (true::r))[6*m]?.getD false=true := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 6*(m+1)=6*m+6 by omega]
    exact ih

theorem highCell (m : ℕ) :
    (view (display (m+1) long)).2 (Int.ofNat (6*m+6))=true :=
  marked m [true,false,true,true]

private theorem lightCone {M : Machine 17} {x : Config 17} {j : ℕ}
    (hit : run M (blank 3) j=some x) (k : ℤ) (far : (j:ℤ)<k) : x.2 k=false := by
  induction j generalizing x k with
  | zero =>
    rw [←Option.some.inj hit]
    rfl
  | succ j ih =>
    change (run M (blank 3) j).bind (step M)=some x at hit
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
    run (table o) (blank 3) i ≠ run (table o) (blank 3) j := by
  intro eq
  obtain ⟨u,le,earlier⟩ := finiteOrbit lt eq (87+clock j)
  rw [fromBlank] at earlier
  have no := lightCone earlier.symm (Int.ofNat (6*j+6)) (by change (u:ℤ)<↑(6*j+6);omega)
  rw [highCell] at no
  contradiction

end TM17.ResetD
#print axioms TM17.ResetD.pairForever
#print axioms TM17.ResetD.forever
#print axioms TM17.ResetD.highCell
#print axioms TM17.ResetD.nonrepeating
