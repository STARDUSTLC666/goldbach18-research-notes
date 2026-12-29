import Tape68
/-! Halting and full-configuration repetition for arbitrary state budgets.
All equalities compare the complete two-way tapes relative to the head. -/
set_option autoImplicit false
namespace TM17.Orbit
variable {k i j t d : ℕ} {P Q : Machine k} {x y z : Config k}

def Stops (P : Machine k) (x : Config k) (t : ℕ) : Prop :=
  ∃ y, run P x t=some y ∧ step P y=none

def Returns (P : Machine k) (x : Config k) (d : ℕ) : Prop :=
  ∃ t y, run P x t=some y ∧ run P x (t+d)=some y

def Repeats (P : Machine k) (x : Config k) : Prop :=
  ∃ d, 0<d ∧ Returns P x d

theorem later (a : run P x i=some y) (b : run P y j=some z) :
    run P x (i+j)=some z := by rw [run_add,a];exact b

theorem fromCycle (path : run P x i=some y) (cycle : run P y d=some y) :
    Returns P x d :=
  ⟨_,_,path,later path cycle⟩

theorem multiples (cycle : run P x d=some x) (j : ℕ) :
    run P x (j*d)=some x := by
  induction j with
  | zero => rw [Nat.zero_mul];rfl
  | succ j ih => rw [Nat.succ_mul]; exact later ih cycle

theorem shift (h : Returns P x d) :
    ∃ i, ∀ j, i≤j → run P x (j+d)=run P x j := by
  obtain ⟨i,y,a,b⟩ := h
  refine ⟨i,fun j le => ?_⟩
  rw [show j+d=(i+d)+(j-i) by omega,run_add,b]
  conv => rhs;rw [show j=i+(j-i) by omega,run_add,a]

theorem dividesReturn (path : run P x i=some y) (cycle : run P y j=some y)
    (pos : 0<j) (h : Returns P x d) : run P y d=some y := by
  obtain ⟨m,after⟩ := shift h
  have big := Nat.le_mul_of_pos_right m pos
  have v := later path (multiples cycle m)
  have e := after (i+m*j) (by omega)
  rw [run_add P x (i+m*j) d,v] at e
  exact e

theorem noRepeat (path : run P x i=some y)
    (inj : ∀ a b, run P y a=run P y b → a=b) : ¬Repeats P x := by
  rintro ⟨d,pos,h⟩
  obtain ⟨m,after⟩ := shift h
  have q := after (i+m) (by omega)
  rw [Nat.add_assoc,run_add,run_add P x i m,path,Option.bind_some,Option.bind_some] at q
  have := inj _ _ q
  omega

theorem ends (h : Stops P x t) (later : t<j) : run P x j=none := by
  obtain ⟨y,a,b⟩ := h
  rw [show j=t+(1+(j-t-1)) by omega,run_add,a,Option.bind_some,run_add]
  change (step P y).bind _=none
  rw [b];rfl

theorem unique (a : Stops P x t) (b : Stops P x i) : t=i := by
  rcases lt_trichotomy t i with h|h|h
  · obtain ⟨_,e,_⟩ := b
    rw [ends a h] at e;contradiction
  · exact h
  obtain ⟨_,e,_⟩ := a
  rw [ends b h] at e;contradiction

theorem exclusive (a : Repeats P x) (b : Stops P x t) : False := by
  obtain ⟨j,pos,i,y,h,g⟩ := a
  rw [run_add,h,Option.bind_some] at g
  have late := later h (multiples g (t+1))
  have := Nat.le_mul_of_pos_right (t+1) pos
  rw [ends b (by omega : t<i+(t+1)*j)] at late
  contradiction

theorem totalRun (all : ∀ s : Fin k, ∀ b : Bool, act P s b≠none)
    (x : Config k) (t : ℕ) : ∃ y, run P x t=some y := by
  induction t with
  | zero => exact ⟨x,rfl⟩
  | succ t ih =>
    obtain ⟨y,h⟩ := ih
    obtain ⟨mv,e⟩ := Option.ne_none_iff_exists'.mp (all y.1 (y.2 0))
    have ex : ∃ z, step P y=some z := by
      unfold step
      change ∃ z, (act P y.1 (y.2 0)).map _=some z
      rw [e]
      exact ⟨_,rfl⟩
    obtain ⟨z,g⟩ := ex
    exact ⟨z,later h (show run P y 1=some z from g)⟩

end TM17.Orbit
#print axioms TM17.Orbit.dividesReturn
#print axioms TM17.Orbit.noRepeat
#print axioms TM17.Orbit.exclusive
