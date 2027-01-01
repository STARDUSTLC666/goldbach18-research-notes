import PatchChecks
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
namespace QuickStream.Patch
open ZeroStart QuickStream.Deletion

theorem blankStep {p : R} {q u : Fin 16} {d : Bool}
    (e : p q false = some (false,d,u)) :
    iter (step (packaged p)) (frame (seed q)) 1 = some (frame (seed u)) := by
  change step _ _ = _
  rw [QuickStream.Patch.frameStep]
  change ((p q false).map (swing [] [])).map frame = _
  rw [e]
  apply congrArg some
  refine Prod.ext (by cases d <;> rfl) (funext ?_)
  intro i
  cases d <;> cases i with
  | ofNat j => first | rfl | exact SameBits.zeros 2 j
  | negSucc j => first | rfl | exact SameBits.zeros 1 j

theorem fromC : Stops (step (packaged one)) (frame (seed 2)) 687 :=
  stop_join (blankStep (show one 2 false = some (false,false,0) from rfl)) first

theorem fromD : Stops (step (packaged one)) (frame (seed 3)) 688 :=
  stop_join (blankStep (show one 3 false = some (false,true,2) from rfl)) fromC

theorem fromM : Stops (step (packaged one)) (frame (seed 12)) 688 :=
  stop_join (blankStep (show one 12 false = some (false,true,2) from rfl)) fromC

end QuickStream.Patch
#print axioms QuickStream.Patch.fromD
#print axioms QuickStream.Patch.fromM
