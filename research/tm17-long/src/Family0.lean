import FamilyPlan
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 45000
namespace TM17.Long.Family
open Checked
theorem proof0 : certified machine0 18628517 5 (itinerary 0)=true := by decide +kernel
theorem result0 : Reject (fill machine0) 18628517 := reject proof0 (by decide)
end TM17.Long.Family
#print axioms TM17.Long.Family.result0
