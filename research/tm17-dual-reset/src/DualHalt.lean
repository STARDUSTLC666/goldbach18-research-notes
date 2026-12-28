import DualPath
/-! Finite certificates also remember a single zero on the terminal tape.
This one bit bounds a putative unsuccessful row. -/
set_option autoImplicit false
namespace TM17.Dual.Reset

def Answer (o : Hole) : Option ℕ → Prop
  | none => Outcome o none
  | some t => ∃ y, Path o t (signal 7 5) y ∧ clear y ∧
      step (table o) y=none ∧ y.2 100=false

theorem Path.close {o : Hole} {b : Tape 17} {n : ℕ}
    (p : Path o n (signal 7 5) (view b)) (e : safe b = true)
    (h : step (table o) (view b) = none) (far : (view b).2 100 = false) :
    Answer o (some n) := ⟨_,p,sound e,h,far⟩

theorem Answer.forget {o : Hole} {v : Option ℕ} (a : Answer o v) : Outcome o v := by
  cases v with
  | none => exact a
  | some n =>
    obtain ⟨y,p,c,s,_⟩ := a
    exact ⟨y,p,c,s⟩

end TM17.Dual.Reset
#print axioms TM17.Dual.Reset.Path.close
