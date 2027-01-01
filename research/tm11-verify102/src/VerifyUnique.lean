import VerifyStream
/-! Distinct times with a defined configuration always give distinct
configurations on a legal input. In the all-prime case this follows from
the unbounded displacement of the leftmost mark at completed tests. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace TM17.Verify
variable {f : ℕ → ℕ} {s t : ℕ} {x z : Config 11}

theorem repetition (lt : s<t) (a : run table x s=some z) (b : run table x t=some z)
    (u : ℕ) : ∃ r<t, run table x r=run table x u := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    by_cases h : u<t
    · exact ⟨u,h,rfl⟩
    obtain ⟨r,hr,eq⟩ := ih (s+(u-t)) (by omega)
    refine ⟨r,hr,eq.trans ?_⟩
    have rep : run table x (s+(u-t))=run table x (t+(u-t)) := by
      rw [run_add,run_add table x t,a,b]
    rwa [show t+(u-t)=u by omega] at rep

theorem leftBound (h : run table (stream f) t=some z) (i : ℤ) (hi : i< -1-(t:ℤ)) :
    z.2 i=false := by
  induction t generalizing z i with
  | zero =>
    change some (stream f)=some z at h
    cases h
    cases i with
    | ofNat j => change (j:ℤ)< -1-(0:ℕ) at hi;omega
    | negSucc j =>
      change decide (j=0)=false
      exact decide_eq_false (by omega)
  | succ t ih =>
    change (run table (stream f) t).bind (step table)=some z at h
    obtain ⟨y,earlier,next⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨ink,dir,q⟩,_,rfl⟩ := Option.map_eq_some_iff.mp next
    cases dir
    · change (if i+(-1)=0 then ink else y.2 (i+(-1)))=false
      rw [ite_eq_right (by omega)]
      exact ih earlier _ (by omega)
    change (if i+1=0 then ink else y.2 (i+1))=false
    rw [ite_eq_right (by omega)]
    exact ih earlier _ (by omega)

theorem leftMost (f : ℕ → ℕ) (k : ℕ) : (shifted f 0 (base f k)).2 (-1-base f k)=true := by
  change (stream f).2 (-1-(base f k:ℤ)+base f k)=true
  rw [show -1-(base f k:ℤ)+base f k= -1 by omega]
  rfl

theorem unique (v : Legal f) (lt : s<t) (a : run table (stream f) s=some z)
    (b : run table (stream f) t=some z) : False := by
  have rep := repetition lt a b
  by_cases no : Stops f
  · obtain ⟨u,h⟩ := no
    obtain ⟨r,lo,eq⟩ := rep u
    rw [h] at eq
    rw [show t=r+(t-r) by omega,run_add,eq] at b
    contradiction
  have all := (allPrime v).mp no
  obtain ⟨r,lo,eq⟩ := rep (clock f t)
  rw [completed (f:=f) (k:=t) (fun j _ => all j)] at eq
  have lower := baseLarge f t
  have blank := leftBound eq (-1-base f t) (by omega)
  rw [leftMost] at blank
  contradiction

end TM17.Verify
#print axioms TM17.Verify.leftBound
#print axioms TM17.Verify.unique
