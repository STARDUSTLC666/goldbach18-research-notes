import FamilyPlan
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 45000
namespace TM17.Long.Family
open Checked
theorem proof4 : certified machine4 18641697 5 (itinerary 4)=true := by decide +kernel
theorem result4 : Reject (fill machine4) 18641697 := reject proof4 (by decide)
end TM17.Long.Family
#print axioms TM17.Long.Family.result4
