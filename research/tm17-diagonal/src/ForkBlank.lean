import ForkTrace
/-! A finite prefix puts every blank start on a one-directional sweep. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM17.Fork

variable {k : ℕ} {m : Machine k}

def escaping (m : Machine k) (x : Tape k) : Bool :=
  !x.here && match act m x.s false with
  | none => false
  | some (_,dir,s) => s==x.s && (if dir then x.right else x.left).isEmpty

theorem invariant {x : Tape k} (h : escaping m x) :
    ∃ y, finiteStep m x=some y ∧ escaping m y := by
  cases x with
  | mk s l here r =>
    cases here with
    | true => simp [escaping] at h
    | false =>
      cases e : act m s false with
      | none => simp [escaping,e] at h
      | some a =>
        obtain ⟨b,d,z⟩ := a
        cases d
        · simp [escaping,e] at h
          obtain ⟨rfl,rfl⟩ := h
          refine ⟨⟨z,[],false,b::r⟩,?_,?_⟩
          · change (act m z false).map _=_
            rw [e];rfl
          simp [escaping,e]
        simp [escaping,e] at h
        obtain ⟨rfl,rfl⟩ := h
        refine ⟨⟨z,b::l,false,[]⟩,?_,?_⟩
        · change (act m z false).map _=_
          rw [e];rfl
        simp [escaping,e]

def after (m : Machine k) (s : Fin k) (n : ℕ) :=
  (iterate m (vacant s) n).map (escaping m)

theorem safe {s : Fin k} {n : ℕ} (h : after m s n=some true) (t : ℕ) :
    run m (blank s) t ≠ none := by
  have live (u : ℕ) : after m s (n+u)=some true := by
    induction u with
    | zero => exact h
    | succ u ih =>
      obtain ⟨x,g,e⟩ := Option.map_eq_some_iff.mp ih
      obtain ⟨y,f,b⟩ := invariant e
      change ((iterate m (vacant s) (n+u)).bind (finiteStep m)).map (escaping m)=_
      rw [g,Option.bind_some,f]
      exact congrArg some b
  obtain ⟨x,g,_⟩ := Option.map_eq_some_iff.mp (live t)
  have p := iterate_sound g
  intro dead
  rw [view_vacant,Nat.add_comm n t,run_add,dead] at p
  contradiction

theorem initial16 : ∀ s, after table16 s 16=some true := by decide +kernel
theorem initial17 : ∀ s, after table17 s 16=some true := by decide +kernel

theorem blank16 (s : Fin 16) (t : ℕ) : ¬HaltAt table16 (blank s) t := by
  rintro ⟨x,h,e⟩
  apply safe (initial16 s) (t+1)
  rw [run_add,h];exact e

theorem blank17 (s : Fin 17) (t : ℕ) : ¬HaltAt table17 (blank s) t := by
  rintro ⟨x,h,e⟩
  apply safe (initial17 s) (t+1)
  rw [run_add,h];exact e

end TM17.Fork
#print axioms TM17.Fork.blank16
#print axioms TM17.Fork.blank17
