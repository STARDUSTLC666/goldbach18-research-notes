import Prune
/-! B1 is first needed just after 165 defined moves. This shows that
the bound on the time of an actual halt by erasure is attained. -/
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 15000000
namespace TM16.Bridge
open ZeroStart S

def dropB (s : S) (a : Bool) := decide (s=B) && a

def cut (x : Zipper S) :=
  if dropB x.state (front x.fore) then none else tick prog x

theorem cutExact (x : Zipper S) :
    erase dropB (view x)=(cut x).map view := by
  have center : (view x).2 0 = front x.fore := List.headD_eq_getD.symm
  unfold erase cut
  rw [center]
  change (if dropB x.state (front x.fore) then none else step (view x))=_
  split
  · rfl
  · exact stepView x

theorem iterCut (t : ℕ) :
    iter (erase dropB) (startAt B) t=(iter cut (seed B) t).map view := by
  rw [←atStart]
  induction t with
  | zero => rfl
  | succ t ih =>
    change (iter (erase dropB) _ t).bind _=((iter _ _ t).bind _).map view
    rw [ih]
    cases iter cut (seed B) t with
    | none => rfl
    | some y => exact cutExact y

theorem sharp : Stops (erase dropB) (startAt B) 165 := by
  have a : ((iter cut (seed B) 165).map
      fun x => dropB x.state (front x.fore))=some true := rfl
  obtain ⟨x,e,v⟩ := Option.map_eq_some_iff.mp a
  refine ⟨view x,by rw [iterCut,e];rfl,?_⟩
  rw [cutExact]
  simp [cut,v]

end TM16.Bridge
#print axioms TM16.Bridge.sharp
