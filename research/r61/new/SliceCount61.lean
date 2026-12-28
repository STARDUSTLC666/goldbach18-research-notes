import Total61
import Slice61
/-! Exact sizes within the three two-entry search spaces, before
deducting the branch overlaps. -/
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 60000
namespace Goldbach18.Masks61
open Finset

def inPlan (s : Start) (x y : Bool) :=
  (patterns.map (amount (plan s x y))).sum

def subtotal (s : Start) := (inPlan s true false, inPlan s false true, inPlan s false false)

theorem one : subtotal .one = (299,152,1) := by decide +kernel
theorem fast : subtotal .fast = (22133,11258,73) := by decide +kernel
theorem mid : subtotal .mid = (27320,11116,73) := by decide +kernel

end Goldbach18.Masks61
#print axioms Goldbach18.Masks61.one
#print axioms Goldbach18.Masks61.fast
#print axioms Goldbach18.Masks61.mid
