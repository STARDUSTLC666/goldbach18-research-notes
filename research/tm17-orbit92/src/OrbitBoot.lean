import OrbitPairs
/-! The blank start generates both odd fields internally.
State D is index 3. An explicit relabeling below the main result
will put the initial state at index 0. -/
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
namespace TM17.Orbit

def start : Tape 17 := R 3 [false,false] []
def early : Tape 17 := R 1 [false,false,false,true,false,true,false,false] []
def firstPair : Tape 17 := L 15 (one 4 [false,false]) [false,true,true,true,true]
theorem clean : view start = blank 3 := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | ofNat j => cases j <;> rfl
  | negSucc j => exact allZero_zero 2 allZero_nil j

theorem first : Go table 149 start firstPair := by
  have a : Go table 42 start early := rfl
  have b : Go table 107 early firstPair := rfl
  exact a.plus b

theorem boot : run table (blank 3) 153 = some (input 3 3) := by
  rw [←clean]
  exact iterate_sound (first.plus (show Go table 4 firstPair (entry 3 3 []) from rfl))

theorem total : ∀ (s : Fin 17) (b : Bool), (act table s b).isSome=true := by
  decide +kernel

end TM17.Orbit
#print axioms TM17.Orbit.first
#print axioms TM17.Orbit.boot
#print axioms TM17.Orbit.total
