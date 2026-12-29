import Observe
/-! Three tape positions suffice, without reading any future states. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace TM16.Bridge
open ZeroStart S
abbrev Frame := S × (ℤ → Bool)
def view (x : Zipper S) : Frame := (x.state,cells x.back x.fore)
def step (x : Frame) : Option Frame :=
  (prog x.1 (x.2 0)).map fun (w,d,q) =>
    let shift : Int := if d then 1 else -1
    (q, fun i =>
      let j := i + shift
      if j=0 then w else x.2 j)

theorem stepView (x : Zipper S) :
    step (view x) = (tick prog x).map view := by
  rcases x with ⟨s,l,r⟩
  have center : cells l r 0 = front r := List.headD_eq_getD.symm
  simp only [view, step, center, tick]
  cases prog s (front r) with
  | none => rfl
  | some a =>
    rcases a with ⟨w,d,q⟩
    cases d
    · exact congrArg some (Prod.ext rfl (funext (fun i => (move_l l r w i).symm)))
    · exact congrArg some (Prod.ext rfl (funext (fun i => (move_r l r w i).symm)))

theorem live (x : Frame) : step x ≠ none := by
  have h := total x.1 (x.2 0)
  apply Option.isSome_iff_ne_none.mp
  rw [step,Option.isSome_map]; exact h

def signal (x : Frame) : Prop :=
  x.1=Q ∧ x.2 0=true ∧ x.2 2=false ∧ x.2 (-4)=true

theorem signalView (x : Zipper S) : signal (view x) ↔ alarm x=true := by
  obtain ⟨s,l,r⟩ := x
  change (s=Q ∧ r.getD 0 false=true ∧ r.getD 2 false=false ∧ l.getD 3 false=true) ↔ _
  by_cases h : s=Q
  · subst s
    rcases r with _|⟨a,r⟩
    · simp [alarm]
    cases a
    · simp [alarm,List.getD]
    · simp [alarm,List.getD]
  · cases s <;> first | contradiction | simp [alarm]
end TM16.Bridge
#print axioms TM16.Bridge.signalView
