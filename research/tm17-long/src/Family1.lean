import FamilyPlan
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 45000
namespace TM17.Long.Family
open Checked
theorem proof1 : certified machine1 18628805 5 (itinerary 1)=true := by decide +kernel
theorem result1 : Reject (fill machine1) 18628805 := reject proof1 (by decide)
end TM17.Long.Family
#print axioms TM17.Long.Family.result1
