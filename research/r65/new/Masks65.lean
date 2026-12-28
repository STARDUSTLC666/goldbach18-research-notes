import Tree65
import RowDefs65
/-! A retained bit is necessary for the actual choice of R0. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Goldbach18.Tree65
open Cross49 Masks61 Rows65

def table (T : Tree) (R : Rows) : Bool :=
  R.all fun u => decide (u.2=(RMask64.full ^^^ cuts u.1 T))

theorem cover {s : Start} {T : Tree} {R : Rows} (t : test s T=true)
    (ok : table T R=true) : Guards s R := by
  intro w z h v u hu e
  have a : u.2=(RMask64.full ^^^ cuts u.1 T) :=
    of_decide_eq_true (List.all_eq_true.mp ok u hu)
  change RMask64.row w=u.1 at e
  rw [a,←e,Nat.testBit_xor,RMask64.whole,denied t h v]
  rfl

lemma chain {s : Start} {R U : Rows} (a : Guards s R) (b : Guards s U) : Guards s (R++U) := by
  intro w z h v u e
  rcases List.mem_append.mp e with f|f
  · exact a h v u f
  exact b h v u f

end Goldbach18.Tree65
#print axioms Goldbach18.Tree65.cover
#print axioms Goldbach18.Tree65.chain
