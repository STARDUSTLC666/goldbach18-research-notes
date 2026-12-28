import FamilyPlan
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 45000
namespace TM17.Long.Family
open Checked
theorem proof2 : certified machine2 18635251 5 (itinerary 2)=true := by decide +kernel
theorem result2 : Reject (fill machine2) 18635251 := reject proof2 (by decide)
end TM17.Long.Family
#print axioms TM17.Long.Family.result2
