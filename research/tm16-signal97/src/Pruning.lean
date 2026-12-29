import Slots
/-! Deleting any nonempty subset of the moves from the total 16-state
machine, without changing the remaining moves, forces an early error. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace TM17.Local16
open Bound16

def Pruned (m : Machine 16) :=
  ∀ i a, act m i a=none ∨ act m i a=act quotient16 i a

theorem deleted {m : Machine 16} (pr : Pruned m) (gap : Missing m) :
    ∃ t, t < 190 ∧ haltAt m (blank 0) t := by
  by_contra h
  have live (t : ℕ) (l : t<190) (x : Config 16) (e : run m (blank 0) t=some x) :
      act m x.1 (x.2 0) ≠ none := by
    intro g
    apply h
    refine ⟨t,l,x,e,?_⟩
    change Option.map _ (act m x.1 (x.2 0))=none
    rw [g]
    rfl
  have eq (t : ℕ) (l : t<190) : run m (blank 0) t=run quotient16 (blank 0) t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      change (run m (blank 0) t).bind (step m)=
        (run quotient16 (blank 0) t).bind (step quotient16)
      rw [←ih (by omega)]
      cases a : run m (blank 0) t with
      | none => rfl
      | some x =>
        have b := (pr x.1 (x.2 0)).resolve_left (live t (by omega) x a)
        change (act m x.1 (x.2 0)).map _ = (act quotient16 x.1 (x.2 0)).map _
        rw [b]
  obtain ⟨i,a,g⟩ := gap
  obtain ⟨t,l,x,e,rfl,rfl⟩ := visited i a
  exact live t l x ((eq t l).trans e) g

theorem cannotPrune {m : Machine 16} (pr : Pruned m) (gap : Missing m) :
    ¬Timing m 0 := by
  intro h
  obtain ⟨t,l,z⟩ := deleted pr gap
  obtain ⟨n,b,hb⟩ := h t z
  exact finite (by omega) b

end TM17.Local16
#print axioms TM17.Local16.deleted
#print axioms TM17.Local16.cannotPrune
