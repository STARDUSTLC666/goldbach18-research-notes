import Roster56
import CostUnique56
/-! Connect the return edge to the language of a clock. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Goldbach18.Wire56
open Port56 Port56Tail

def meter (x : Raw) : Clock (plug x) where
  next := x.1
  take i := decide (x.2 i=0)
  on i := congrArg Prod.snd (entry x i)
  off i := by
    have h : act (board (plug x)) (names i) false=off (x.2 i) :=
      congrArg Prod.fst (entry x i)
    rw [h]
    generalize x.2 i=a
    fin_cases a <;> decide

theorem lang (y : Layout) :
    (y.2.1=0 → Same (meter (wire y)).passes A) ∧
    (y.2.1=1 → Same (meter (wire y)).passes B) ∧
    (y.2.1=2 → Same (meter (wire y)).passes F) := by
  have v := valid y
  have e : (meter (wire y)).reader.slot (dest y.2.1).val=(meter (wire y)).reader.slot 7 :=
    (visit y _).trans (last y).symm
  refine ⟨fun h => firstA (meter (wire y)).reader v ?_,
    fun h => firstB (meter (wire y)).reader v ?_,fun h => firstF (meter (wire y)).reader v ?_⟩
  all_goals rw [h] at e;exact e

theorem escape (y : Layout) (h : y.2.1=1) : Escape (plug (wire y)) :=
  injective_B (change_test (meter (wire y)).asTest ((lang y).2.1 h))

end Goldbach18.Wire56
#print axioms Goldbach18.Wire56.lang
#print axioms Goldbach18.Wire56.escape
