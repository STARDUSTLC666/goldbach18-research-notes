import QueueSpec
/-! A deliberate negative test on an odd input. The odd target 11
has no representation. The following encoded 8 is still on tape. -/
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 16384
namespace TM17.Queue

def exampleLog := certificate 3 3 (certificate 2 2 [])
def exampleFinal := terminal 11 exampleLog (frame 8 [])

theorem exampleGo :
    Go table 2072 (start [] (feed [4,6,11,8] [])) exampleFinal := by
  unfold Go
  decide +kernel

theorem exampleHalt : HaltAt normalized (seed [4,6,11,8]) 2072 :=
  (liftHalt swap swap undo (input [4,6,11,8]) 2072).mpr
    ⟨view exampleFinal,iterate_sound exampleGo,undefined 11 _ _⟩

theorem exampleTime (t : ℕ) : HaltAt normalized (seed [4,6,11,8]) t ↔ t=2072 := by
  change HaltAt (image swap swap) (lift swap (input [4,6,11,8])) t ↔ _
  rw [liftHalt swap swap undo,haltStep,ne_eq]
  have f (j : ℕ) : run table (input [4,6,11,8]) j=none ↔ 2072<j :=
    afterStop (iterate_sound exampleGo) (undefined 11 _ _)
  rw [f,f]
  omega

end TM17.Queue
#print axioms TM17.Queue.exampleHalt
#print axioms TM17.Queue.exampleTime

