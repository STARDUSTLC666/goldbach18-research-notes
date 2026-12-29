import Tape68
/-! Finite-speed witness for repetitions of a head-relative configuration.
The left and right bounds count cells relative to the initial head. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace TM17.Repeat
variable {k : ℕ} {m : Machine k} {x y : Config k} {i j t a b : ℕ}

def inside (x : Config k) (a b : ℕ) :=
  ∀ u, x.2 u=true → -(a : ℤ)≤u ∧ u≤(b : ℤ)

theorem inside.next (e : inside x a b) (g : step m x=some y) : inside y (a+1) (b+1) := by
  unfold step at g
  obtain ⟨⟨bit,d,s⟩,_,rfl⟩ := Option.map_eq_some_iff.mp g
  intro u
  cases d
  · change (if u+(-1)=0 then bit else x.2 (u+(-1)))=true → _
    split
    · omega
    intro h
    have := e _ h
    omega
  change (if u+1=0 then bit else x.2 (u+1))=true → _
  split
  · omega
  intro h
  have := e _ h
  omega

theorem inside.after (e : inside x a b) (g : run m x t=some y) :
    inside y (a+t) (b+t) := by
  induction t generalizing y with
  | zero =>
    change some x=some y at g
    obtain rfl := Option.some.inj g
    exact e
  | succ t ih =>
    change (run m x t).bind (step m)=some y at g
    cases h : run m x t with
    | none => rw [h] at g;contradiction
    | some z =>
      rw [h] at g
      exact (ih h).next g

theorem earlier (lt : i<j) (same : run m x i=run m x j) (u : ℕ) :
    ∃ v<j, run m x v=run m x u := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    by_cases short : u<j
    · exact ⟨u,short,rfl⟩
    obtain ⟨v,hv,e⟩ := ih (i+(u-j)) (by omega)
    refine ⟨v,hv,e.trans ?_⟩
    rw [run_add,same,←run_add,show j+(u-j)=u by omega]

def repeatAt (m : Machine k) (x : Config k) (j : ℕ) :=
  ∃ i<j, ∃ y, run m x i=some y ∧ run m x j=some y

def cycleFrom (m : Machine k) (x : Config k) :=
  ∃ y, reaches m x y ∧ reaches m y y

theorem cycleFrom.start (g : reaches m x y) (h : cycleFrom m y) : cycleFrom m x := by
  obtain ⟨z,r,s⟩ := h
  exact ⟨z,g.trans r,s⟩

theorem cycleFrom.repeat (h : cycleFrom m y) (g : run m x t=some y) :
    ∃ j, repeatAt m x j := by
  obtain ⟨z,⟨u,_,a⟩,v,pos,b⟩ := h
  have s : run m x (t+u)=some z := by rw [run_add,g,Option.bind_some,a]
  exact ⟨t+u+v,t+u,by omega,z,s,by rw [run_add,s,Option.bind_some,b]⟩

theorem speed (e : inside x a b) (lt : i<j) (same : run m x i=run m x j)
    (g : run m x t=some y) {u v : ℤ} (lo : y.2 u=true) (hi : y.2 v=true) :
    v-u+2 ≤ (a : ℤ)+b+2*j := by
  obtain ⟨w,l,r⟩ := earlier lt same t
  have f := e.after (r.trans g)
  have := f u lo
  have := f v hi
  omega

end TM17.Repeat
#print axioms TM17.Repeat.earlier
#print axioms TM17.Repeat.speed
#print axioms TM17.Repeat.cycleFrom.repeat
